import Std

/-!
四查询分解。I、J、K 分别给第一层查询、第二层查询和重构系数编号。
有限时，每个随机带等可能。隐私采用随机带上的双射来表述，
因而没有统计误差，也无需枚举视图的全部可能值。
-/
namespace DPF.Gate

abbrev Bits (I : Type) := I → Bool

def add {I : Type} (a b : Bits I) : Bits I := fun i => Bool.xor (a i) (b i)
def zero {I : Type} : Bits I := fun _ => false

/-- 对每条查询，answer 表示公开答案同最后一个参数的内积。
    只要它对最后一参可加，其他部分均可任意。 -/
structure Params (U X I J K : Type) where
  mu : U → Bits I
  eta : Bits I → Bits J
  coeff : U → Bits I → Bits K
  answer : X → Bits J → Bits K → Bool
  linear : ∀ x q m n, answer x q (add m n) = Bool.xor (answer x q m) (answer x q n)

/-- 七个字段均为独立随机向量。m01 和 m00 即使掩盖同一系数也不复用。 -/
structure Tape (I J K : Type) where
  q : Bits I
  a : Bits J
  b : Bits J
  m00 : Bits K
  m01 : Bits K
  m10 : Bits K
  m11 : Bits K

/-- 三条记录，每条包含查询和一份掩码。最后一个角色的第三条是固定零记录。 -/
structure Key (J K : Type) where
  first : Bits J × Bits K
  second : Bits J × Bits K
  third : Bits J × Bits K

variable {U X I J K : Type} (p : Params U X I J K)

def q1 (u : U) (q : Bits I) := add q (p.mu u)

/-- 生成时不使用公开求值输入 x。角色 0、1、2 对应文中的第 1、2、3 方。 -/
def gen (u : U) (r : Tape I J K) (i : Fin 3) : Key J K :=
  let t := q1 p u r.q
  let c := p.coeff u r.q
  let d := p.coeff u t
  let a' := add r.a (p.eta r.q)
  let b' := add r.b (p.eta t)
  if i.val = 0 then
    ⟨(r.a, r.m00), (r.b, add r.m10 d), (b', r.m11)⟩
  else if i.val = 1 then
    ⟨(r.a, add r.m00 c), (a', r.m01), (b', add r.m11 d)⟩
  else
    ⟨(a', add r.m01 c), (r.b, r.m10), (zero, zero)⟩

def eval (x : X) (k : Key J K) : Bool :=
  Bool.xor (Bool.xor (p.answer x k.first.1 k.first.2)
    (p.answer x k.second.1 k.second.2)) (p.answer x k.third.1 k.third.2)

/-- 第一层每个分支对最终答案的贡献。 -/
def branch (u : U) (x : X) (q : Bits I) (a : Bits J) : Bool :=
  Bool.xor (p.answer x a (p.coeff u q))
    (p.answer x (add a (p.eta q)) (p.coeff u q))

def four (u : U) (x : X) (q : Bits I) (a b : Bits J) : Bool :=
  Bool.xor (branch p u x q a) (branch p u x (q1 p u q) b)

private theorem answer_zero (x : X) (q : Bits J) : p.answer x q zero = false := by
  have h : add (zero : Bits K) zero = zero := rfl
  have h' := p.linear x q zero zero
  rw [h] at h'
  cases e : p.answer x q zero <;> simp [e] at h' ⊢

/-- 四条边上的两个端点相加抵消掩码。 -/
private theorem cancel_edges : ∀ a b c d A B C D : Bool,
    Bool.xor
      (Bool.xor
        (Bool.xor (Bool.xor a (Bool.xor c C)) d)
        (Bool.xor (Bool.xor (Bool.xor a A) b) (Bool.xor d D)))
      (Bool.xor (Bool.xor (Bool.xor b B) c) false) =
    Bool.xor (Bool.xor A B) (Bool.xor C D) := by decide

/-- 对任意随机带，三个本地输出的 XOR 精确等于四查询表达式。 -/
theorem recover (u : U) (x : X) (r : Tape I J K) :
    Bool.xor
      (Bool.xor (eval p x (gen p u r 0)) (eval p x (gen p u r 1)))
      (eval p x (gen p u r 2)) = four p u x r.q r.a r.b := by
  unfold eval
  simp only [gen, Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl,
    Nat.one_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
  rw [p.linear, p.linear, p.linear, p.linear, answer_zero]
  exact cancel_edges _ _ _ _ _ _ _ _

/-- 若给出了两次二方分解，就得到原函数。mid 已包含第一层重构系数。 -/
theorem correct (G : X → U → Bool) (mid : U → X → Bits I → Bool)
    (first : ∀ u x q, Bool.xor (mid u x q) (mid u x (q1 p u q)) = G x u)
    (second : ∀ u x q a, branch p u x q a = mid u x q)
    (u : U) (x : X) (r : Tape I J K) :
    Bool.xor
      (Bool.xor (eval p x (gen p u r 0)) (eval p x (gen p u r 1)))
      (eval p x (gen p u r 2)) = G x u := by
  rw [recover, four, second, second, first]

/-! ### 随机带双射

已知旧偏移 s 和新偏移 t，将随机向量 a 平移成 a+s+t。
每个偏移都只依赖更早的字段，因此可以按相反的秘密次序逆变换。
-/

def move {L : Type} (a s t : Bits L) : Bits L := add (add a s) t

private theorem move_view {L : Type} (a s t : Bits L) :
    add (move a s t) t = add a s := by
  funext l
  change Bool.xor (Bool.xor (Bool.xor (a l) (s l)) (t l)) (t l) = Bool.xor (a l) (s l)
  cases a l <;> cases s l <;> cases t l <;> rfl

private theorem move_inv {L : Type} (a s t : Bits L) :
    move (move a s t) t s = a := by
  change add (add (move a s t) t) s = a
  rw [move_view]
  funext l
  change Bool.xor (Bool.xor (a l) (s l)) (s l) = a l
  cases a l <;> cases s l <;> rfl

private theorem q1_move (u v : U) (q : Bits I) :
    q1 p v (move q (p.mu u) (p.mu v)) = q1 p u q :=
  move_view _ _ _

/-- 角色 0 看到第二分支的两条查询，保留 q1。
    角色 1 看到第一分支的两条查询，保留 q 和偏移后的 b。
    角色 2 看到两条不同分支的查询，保留 q、a、b 即可。 -/
def mask (u v : U) (i : Fin 3) (r : Tape I J K) : Tape I J K :=
  let t := q1 p u r.q
  let t' := q1 p v r.q
  if i.val = 0 then
    { r with
      q := move r.q (p.mu u) (p.mu v)
      m10 := move r.m10 (p.coeff u t) (p.coeff v t) }
  else if i.val = 1 then
    { r with
      b := move r.b (p.eta t) (p.eta t')
      m00 := move r.m00 (p.coeff u r.q) (p.coeff v r.q)
      m11 := move r.m11 (p.coeff u t) (p.coeff v t') }
  else
    { r with m01 := move r.m01 (p.coeff u r.q) (p.coeff v r.q) }

/-- 双射的逆映射由交换秘密得到。 -/
theorem mask_inv (u v : U) (i : Fin 3) (r : Tape I J K) :
    mask p v u i (mask p u v i r) = r := by
  by_cases h : i.val = 0
  · simp [mask, h, q1_move, move_inv]
  · by_cases h' : i.val = 1 <;> simp [mask, h, h', move_inv]

/-- 保留整个子秘密，包含所有查询及系数份额，而非只保留求值比特。 -/
theorem private_view (u v : U) (i : Fin 3) (r : Tape I J K) :
    gen p v (mask p u v i r) i = gen p u r i := by
  by_cases h : i.val = 0
  · simp [gen, mask, h, q1_move, move_view]
  · by_cases h' : i.val = 1 <;> simp [gen, mask, h, h', move_view]

end DPF.Gate
