import DPF.Combine
import DPF.Riemann

/-!
一个明确的外部数学接口。只涉及有限域、点、函数空间与它们的维数。
其中没有参与方、点函数、DPF、树分配、隐私事件或密钥长度的前提。
-/
namespace DPF.AG
open Gate Size

section
variable {I W R L X T M K P : Type} [Lean.Grind.Field K] [DecidableEq P]
    [DecidableEq X] [DecidableEq M] {S C h t s e m g ℓ q j : Nat}
    {γ x ε : Rat}

/-- The curve instance uses two Riemann–Roch cardinalities. -/
theorem combine (ps : List P) (nd : ps.Nodup) (all : ∀ p, p ∈ ps)
    (limits : Size.Layout (V S) h ps.length m)
    (stop : Asymptotic.Choice S C h ps.length t limits.D γ x)
    (over : 2*(ps.length:Rat) ≤ γ*limits.n₀)
    (src : Placement.Inputs limits ε)
    (pos : 0 < limits.D) (big : 64*limits.D ≤ s)
    (pts : m+1 = (s-1)*s^e) (genus : g ≤ s^e) (he : ℓ = Divisor.ell s e m limits.D)
    (a : Basis I W R L m ℓ limits.D g) (ids : a.ids.Nodup)
    (rr : RR a q) (z : Grid a X T M K)
    (random : List R) (hr : ∀ r, r ∈ random)
    (levels : 2*h ≤ j) (jpos : 1 ≤ j) (height : j+1 ≤ 2^(V S))
    (width : (pairs z.digits a.bits).length ≤ Shift.width j) :
    ∃ d : Scheme P (X × Bool) X, IsDPF ps t (General.cost (V S) h) d := by
  classical
  have bd : limits.D*ℓ < m := by
    rw [he]
    exact (Divisor.parameters pos big pts genus (Nat.zero_le _)).1
  have sm : ∀ b : I → Bool, (a.ids.filter b).length ≤ m/(4*limits.D) → z.enc.Rank b :=
    rr.rank z.embed z.digits z.digitsFull pos big pts genus he
  exact from_grid ps nd all limits stop over src pos a ids z bd sm
    random hr levels jpos height width

end

structure Layer (s e m D r : Nat) where
  g : Nat
  genus : g ≤ s^e
  r₀ : Nat
  l₀ : Nat
  a : Basis (Fin m) (Fin r) (Fin r₀) (Fin l₀) m (Divisor.ell s e m D) D g
  ids : a.ids.Nodup
  bits : a.bits.length = r
  rr : RR a (s^2)
  K : Type
  field : Lean.Grind.Field K
  write : K → Bits (Fin r)
  read : Bits (Fin r) → K
  left : ∀ k, read (write k) = k
  right : ∀ w, write (read w) = w
  one : letI := field; write 1 = a.one
  zero : letI := field; write 0 = Gate.zero
  affine : letI := field; ∀ f, a.mem 1 f → ∀ c d : K,
    a.mem 1 (fun i => write (c * read (f i) + d))

/-- Garcia–Stichtenoth 塔与 Riemann–Roch 的外部输入。
    大空间只在 Dℓ<m 的范围内使用。 -/
def Tower : Prop :=
  ∀ s e m D r : Nat, (∃ k : Nat, 1 ≤ k ∧ s = 2^k) →
    1 ≤ e → m+1 = (s-1)*s^e → 0 < D → 64*D ≤ s → s^2 = 2^r →
    Nonempty (Layer s e m D r)

namespace Layer
variable {s e m D r d b : Nat} {X : Type} (a : Layer s e m D r)

theorem letters (h : b ≤ s^2) :
    ∃ letter : Fin b → a.K, ∀ u v, letter u = letter v → u = v := by
  obtain ⟨ws,nd,_,len⟩ := a.rr.field
  have valid (i : Fin b) : i.val < ws.length := by omega
  let f := fun i : Fin b => ws[i.val]'(valid i)
  refine ⟨fun i => a.read (f i), ?_⟩
  intro i j eq
  have e : f i = f j := by
    rw [← a.right (f i), ← a.right (f j)]
    exact congrArg a.write eq
  exact Fin.ext (nd.getElem_inj.mp e)

include a in
theorem stage {P : Type} [DecidableEq P] [DecidableEq X] {S C h t j : Nat}
    {γ x ε : Rat} (ps : List P) (nd : ps.Nodup) (all : ∀ p, p ∈ ps)
    (limits : Size.Layout (V S) h ps.length m) (eqD : limits.D = D)
    (stop : Asymptotic.Choice S C h ps.length t D γ x)
    (over : 2*(ps.length:Rat) ≤ γ*limits.n₀)
    (src : Placement.Inputs limits ε)
    (pos : 0 < D) (big : 64*D ≤ s)
    (pts : m+1 = (s-1)*s^e)
    (levels : 2*h ≤ j) (jpos : 1 ≤ j) (height : j+1 ≤ 2^(V S))
    (width : d*r ≤ Shift.width j) (small : d*b ≤ D) (abc : b ≤ s^2)
    (repr : Option X → Fin d → Fin b) (inj : ∀ u v, repr u = repr v → u = v) :
    ∃ scheme : Scheme P (X × Bool) X, IsDPF ps t (General.cost (V S) h) scheme := by
  subst D
  letI := a.field
  obtain ⟨letter,distinct⟩ := a.letters abc
  let z : Grid a.a X (Fin d) (Fin b) a.K := {
    digits := List.finRange d
    digitsFull := List.mem_finRange
    abc := List.finRange b
    abcFull := List.mem_finRange
    small := by simpa
    repr := repr
    inj := inj
    letter := letter
    distinct := distinct
    write := a.write
    read := a.read
    read_write := a.left
    write_one := a.one
    write_zero := a.zero
    affine := a.affine }
  refine combine ps nd all limits stop over src pos big pts a.genus rfl
    a.a a.ids a.rr z (List.finRange a.r₀) List.mem_finRange levels jpos height ?_
  have hp (xs : List (Fin d)) : (pairs xs a.a.bits).length = xs.length*r := by
    unfold pairs
    induction xs <;> simp_all [a.bits, Nat.succ_mul,Nat.add_comm]
  simpa only [hp,z,List.length_finRange] using width

end Layer
end DPF.AG
