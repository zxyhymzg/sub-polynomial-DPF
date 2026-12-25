import DPF.Coordinates

/-!
从差分恒等式到一次二方分解。这里不要求系数 f_A 线性。
只在公开查询变换 Θ 上使用可加性；所有 x 只作为公开求值时的输入。
-/
namespace DPF.Coordinates
open DPF.Gate

variable {S A Y Z I U X L : Type}

theorem dot_zero (ss : List S) (c : Bits S) :
    dot ss c (fun _ => false) = false := by
  unfold dot
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [total, ih, Bool.and_false]; rfl

theorem dot_total (ss : List S) (ls : List L) (c : Bits S) (f : L → Bits S) :
    dot ss c (fun s => total ls (fun l => f l s)) =
    total ls (fun l => dot ss c (f l)) := by
  induction ls with
  | nil => exact dot_zero ss c
  | cons l ls ih =>
    change dot ss c (add (f l) (fun s => total ls (fun j => f j s))) =
      Bool.xor (dot ss c (f l)) (total ls (fun j => dot ss c (f j)))
    rw [dot_add_right, ih]

theorem dot_weight (ss : List S) (b : Bool) (c d : Bits S) :
    dot ss c (fun s => b && d s) = (b && dot ss c d) := by
  cases b
  · simp only [Bool.false_and, dot_zero]
  · simp only [Bool.true_and]

/-- f 列出 H 的各个系数在某个查询上的值。
    对 d 求转置乘积，得到沿秘密单项式坐标编号的答案。 -/
def transpose (aa : List A) (d : A → Bits S) (f : Bits A) : Bits S :=
  fun s => total aa (fun a => d a s && f a)

theorem dot_transpose (ss : List S) (aa : List A) (c : Bits S) (d : A → Bits S) (f : Bits A) :
    dot ss c (transpose aa d f) = dot aa (fun a => dot ss c (d a)) f := by
  unfold transpose
  rw [dot_total ss aa c (fun a s => d a s && f a)]
  refine congrArg (total aa) (funext fun a => ?_)
  cases f a
  · simp only [Bool.and_false, dot_zero]
  · simp only [Bool.and_true]

/-- value z y = ∑_A z^A f_A(y)，在 δ(z) 方向做差分后得到 target z。 -/
structure ShiftFormula (Z Y A : Type) where
  tags : List A
  mon : Z → Bits A
  coeff : Bits Y → Bits A
  delta : Z → Bits Y
  target : Z → Bool
  shift : ∀ z y,
    Bool.xor (dot tags (mon z) (coeff y))
      (dot tags (mon z) (coeff (add y (delta z)))) = target z

/-- 选择公开参数与函数。list 和 weight 分别为式 (1) 的求和下标和系数。
    当输出为向量时，可按坐标分别选择 weight。 -/
structure Subst (h : ShiftFormula Z Y A) (U X I S L : Type)
    (ss : List S) (mu : U → Bits I) (c : U → Bits S) where
  list : List L
  weight : X → L → Bool
  z : X → L → U → Z
  theta : X → L → Bits I → Bits Y
  d : X → L → A → Bits S
  linear : ∀ x l q r, theta x l (add q r) = add (theta x l q) (theta x l r)
  map_shift : ∀ x l u, theta x l (mu u) = h.delta (z x l u)
  map_coeff : ∀ x l u a, dot ss (c u) (d x l a) = h.mon (z x l u) a

namespace Subst
variable {h : ShiftFormula Z Y A} {ss : List S} {mu : U → Bits I} {c : U → Bits S}
variable (b : Subst h U X I S L ss mu c)

/-- 单个乘积项对公开答案 B 的贡献。 -/
def row (x : X) (q : Bits I) (l : L) : Bits S :=
  transpose h.tags (b.d x l) (h.coeff (b.theta x l q))

theorem weighted_row (x : X) (u : U) (q : Bits I) (l : L) :
    dot ss (c u) (b.row x q l) =
    dot h.tags (h.mon (b.z x l u)) (h.coeff (b.theta x l q)) := by
  rw [row, dot_transpose, show (fun a => dot ss (c u) (b.d x l a)) =
    h.mon (b.z x l u) from funext (b.map_coeff x l u)]

theorem recover_row (x : X) (u : U) (q : Bits I) (l : L) :
    dot ss (c u) (add (b.row x q l) (b.row x (add q (mu u)) l)) =
    h.target (b.z x l u) := by
  rw [dot_add_right, weighted_row, weighted_row, b.linear, b.map_shift]
  exact h.shift _ _

def G (x : X) (u : U) : Bool :=
  total b.list (fun l => b.weight x l && h.target (b.z x l u))

def B (x : X) (q : Bits I) : Bits S :=
  fun s => total b.list (fun l => b.weight x l && b.row x q l s)

/-- 式 (3)。两条查询对所有乘积项通用，均无需在生成阶段知道 x。 -/
theorem one_step (u : U) (x : X) (q : Bits I) :
    dot ss (c u) (add (b.B x q) (b.B x (add q (mu u)))) = b.G x u := by
  have merged : add (b.B x q) (b.B x (add q (mu u))) =
      fun s => total b.list (fun l =>
        b.weight x l && add (b.row x q l) (b.row x (add q (mu u)) l) s) := by
    funext s
    have t := total_add b.list (fun l => b.weight x l && b.row x q l s)
      (fun l => b.weight x l && b.row x (add q (mu u)) l s)
    unfold add at t
    simp only [B, add, Bool.and_xor_distrib_left]
    exact t.symm
  rw [merged, dot_total ss b.list (c u) (fun l s =>
    b.weight x l && add (b.row x q l) (b.row x (add q (mu u)) l) s)]
  refine congrArg (total b.list) (funext fun l => ?_)
  rw [dot_weight, recover_row]

end Subst


/-! ### 两层的连接 -/
section TwoSteps
variable {Z' A' Y' J T L' : Type}
variable {h : ShiftFormula Z Y A} {ss : List S} {mu : U → Bits I} {c : U → Bits S}
variable {h' : ShiftFormula Z' Y' A'} {tt : List T} {eta : Bits I → Bits J} {d : Bits I → Bits T}
variable (b : Subst h U X I S L ss mu c)
variable (a : S → Subst h' (Bits I) X J T L' tt eta d)

/-- 每个 S 坐标有一个第二层求值任务，它们使用同一对查询。 -/
def layers (_ : Subst h U X I S L ss mu c)
    (a : S → Subst h' (Bits I) X J T L' tt eta d) : Layers U X I J S T where
  ss := ss
  tt := tt
  mu := mu
  eta := eta
  left := c
  right := d
  D x q s := (a s).B x q

theorem layers_first : First (layers b a) b.G b.B :=
  fun u x q => b.one_step u x q

/-- 连接条件只要求下一层的公开目标是上一层的公开答案。 -/
theorem layers_second (link : ∀ s x q, (a s).G x q = b.B x q s) :
    Second (layers b a) b.B := by
  intro q x r s
  exact ((a s).one_step q x r).trans (link s x q)

/-- 从两次差分恒等式到三方密钥求值，不再要求显式给出式 (3)。 -/
theorem two_steps (link : ∀ s x q, (a s).G x q = b.B x q s)
    (u : U) (x : X) (r : Tape I J (S × T)) :
    let p := params (layers b a)
    Bool.xor (Bool.xor (eval p x (gen p u r 0)) (eval p x (gen p u r 1)))
      (eval p x (gen p u r 2)) = b.G x u :=
  correct (layers b a) b.G b.B (layers_first b a) (layers_second b a link) u x r
end TwoSteps

end DPF.Coordinates
