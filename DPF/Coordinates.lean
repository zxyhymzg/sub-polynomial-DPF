import DPF.Gate

/-!
从两层按坐标重构到三份密钥。

ss 和 tt 是两次使用式 (3) 时的单项式下标列表，可在应用时取为所有
|S| ≤ 3j、|T| ≤ 3(j-1) 的下标。证明只依赖按同一顺序求和，无须假设无重复。
-/
namespace DPF.Coordinates
open DPF.Gate

variable {U X I J S T : Type}

def total : List S → Bits S → Bool
  | [], _ => false
  | i :: l, a => Bool.xor (a i) (total l a)

private theorem xor4 : ∀ a b c d : Bool,
    Bool.xor (Bool.xor a b) (Bool.xor c d) =
    Bool.xor (Bool.xor a c) (Bool.xor b d) := by decide

theorem total_add (l : List S) (a b : Bits S) :
    total l (add a b) = Bool.xor (total l a) (total l b) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [total, ih, total, total]
    exact xor4 _ _ _ _

def dot (l : List S) (a b : Bits S) : Bool :=
  total l (fun s => a s && b s)

private theorem mul_xor : ∀ a b c : Bool,
    (a && Bool.xor b c) = Bool.xor (a && b) (a && c) := by decide

private theorem xor_mul : ∀ a b c : Bool,
    (Bool.xor a b && c) = Bool.xor (a && c) (b && c) := by decide

theorem dot_add_left (l : List S) (a b c : Bits S) :
    dot l (add a b) c = Bool.xor (dot l a c) (dot l b c) := by
  unfold dot
  rw [← total_add]
  exact congrArg (total l) (funext fun i => xor_mul (a i) (b i) (c i))

theorem dot_add_right (l : List S) (a b c : Bits S) :
    dot l a (add b c) = Bool.xor (dot l a b) (dot l a c) := by
  unfold dot
  rw [← total_add]
  exact congrArg (total l) (funext fun i => mul_xor (a i) (b i) (c i))

theorem dot_scale (l : List S) (c : Bool) (a b : Bits S) :
    dot l (fun i => c && a i) b = (c && dot l a b) := by
  unfold dot
  induction l with
  | nil => cases c <;> rfl
  | cons i l ih =>
    rw [total, total, ih, mul_xor, Bool.and_assoc]

/-- c_{ab}(s,t) = u^s q_a^t。 -/
def outer (a : Bits S) (b : Bits T) : Bits (S × T) :=
  fun st => a st.1 && b st.2

/-- 将最后一级的全部坐标同掩码向量做内积。 -/
def contract (ss : List S) (tt : List T) (M : Bits (S × T)) (D : S → Bits T) :=
  total ss (fun s => dot tt (fun t => M (s, t)) (D s))

theorem contract_add (ss : List S) (tt : List T) (M N : Bits (S × T)) (D : S → Bits T) :
    contract ss tt (add M N) D =
      Bool.xor (contract ss tt M D) (contract ss tt N D) := by
  unfold contract
  rw [← total_add]
  refine congrArg (total ss) (funext fun s => ?_)
  exact dot_add_left tt (fun t => M (s,t)) (fun t => N (s,t)) (D s)

theorem contract_outer (ss : List S) (tt : List T)
    (a : Bits S) (b : Bits T) (D : S → Bits T) :
    contract ss tt (outer a b) D = dot ss a (fun s => dot tt b (D s)) := by
  refine congrArg (total ss) (funext fun s => ?_)
  exact dot_scale tt (a s) b (D s)

/-- 两次分解所用的公开函数。D 仅由 x 和末层查询确定，
    与原始秘密以及前两层重构时使用的系数无关。 -/
structure Layers (U X I J S T : Type) where
  ss : List S
  tt : List T
  mu : U → Bits I
  eta : Bits I → Bits J
  left : U → Bits S
  right : Bits I → Bits T
  D : X → Bits J → S → Bits T

variable (w : Layers U X I J S T)

def params : Params U X I J (S × T) where
  mu := w.mu
  eta := w.eta
  coeff u q := outer (w.left u) (w.right q)
  answer x a m := contract w.ss w.tt m (w.D x a)
  linear x a m n := contract_add w.ss w.tt m n (w.D x a)

/-- 两次式 (3) 中第一层的重构等式。 -/
def First (G : X → U → Bool) (B : X → Bits I → Bits S) : Prop :=
  ∀ u x q, dot w.ss (w.left u) (add (B x q) (B x (add q (w.mu u)))) = G x u

/-- 第二层的重构对 B 的每个输出坐标分别成立。 -/
def Second (B : X → Bits I → Bits S) : Prop :=
  ∀ q x a s, dot w.tt (w.right q)
    (add (w.D x a s) (w.D x (add a (w.eta q)) s)) = B x q s

theorem combine (B : X → Bits I → Bits S) (h : Second w B)
    (u : U) (x : X) (q : Bits I) (a : Bits J) :
    branch (params w) u x q a = dot w.ss (w.left u) (B x q) := by
  simp only [branch, params, contract_outer]
  rw [← dot_add_right]
  refine congrArg (dot w.ss (w.left u)) (funext fun s => ?_)
  rw [← h q x a s, dot_add_right]
  rfl

/-- 两个坐标等式足以推出整套生成、求值与 XOR 重构的正确性。 -/
theorem correct (G : X → U → Bool) (B : X → Bits I → Bits S)
    (h₁ : First w G B) (h₂ : Second w B)
    (u : U) (x : X) (r : Tape I J (S × T)) :
    Bool.xor
      (Bool.xor (eval (params w) x (gen (params w) u r 0))
                (eval (params w) x (gen (params w) u r 1)))
      (eval (params w) x (gen (params w) u r 2)) = G x u := by
  refine Gate.correct (params w) G (fun v y q => dot w.ss (w.left v) (B y q))
    ?_ (combine w B h₂) u x r
  intro v y q
  rw [← dot_add_right]
  exact h₁ v y q

end DPF.Coordinates
