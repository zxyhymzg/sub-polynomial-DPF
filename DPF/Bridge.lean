import DPF.ShiftBase
import DPF.Reduction

/-!
连接 H 的表达式与式 (3)。H 可用无限下标来书写，但有效表达式只读取
有限个坐标。因此超出次数界的平移坐标可以置零，绝不要求 Θ 重构它们。
-/
namespace DPF.Coordinates
open DPF.Gate

theorem total_eq_shift {A : Type} (aa : List A) (f : Bits A) :
    total aa f = Shift.total aa f := by
  induction aa with
  | nil => rfl
  | cons a aa ih => rw [total, Shift.total, ih]

def cutMon (r : Nat) (z : Shift.Z) (A : List Nat) : Bool :=
  if A.length ≤ r then Shift.mon A z else false

private theorem cut_shift (k : Nat) (z : Shift.Z) (y : Shift.Y) (us : List (List Nat))
    (hu : ∀ u ∈ us, u.length ≤ k) :
    Shift.prodY us (add y (cutMon k z)) = Shift.prodY us (Shift.shift z y) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [Shift.prodY, Shift.prodY, ih (fun v hv => hu v (List.mem_cons_of_mem u hv))]
    simp only [add, cutMon, hu u (by simp), ↓reduceIte, Shift.shift]

variable {k d r : Nat} {p : Shift.Expr}

theorem eval_eq_dot (hp : Shift.Valid k d r p) (z : Shift.Z) (y : Shift.Y) :
    dot p (fun t => cutMon r z t.1) (fun t => Shift.prodY t.2 y) =
    Shift.eval p z y := by
  rw [dot, total_eq_shift]
  apply Shift.total_congr
  intro t ht
  simp only [cutMon, (hp t ht).1, ↓reduceIte]

theorem eval_cut_shift (hp : Shift.Valid k d r p) (z : Shift.Z) (y : Shift.Y) :
    Shift.eval p z (add y (cutMon k z)) = Shift.eval p z (Shift.shift z y) := by
  apply Shift.total_congr
  intro t ht
  rw [cut_shift k z y t.2 (hp t ht).2.2]

def fromExpr (l : List Nat) (hp : Shift.Valid k d r p)
    (e : ∀ z y, (Shift.eval p z (Shift.shift z y) ^^ Shift.eval p z y) = Shift.mon l z) :
    ShiftFormula Shift.Z (List Nat) Shift.Term where
  tags := p
  mon z t := cutMon r z t.1
  coeff y t := Shift.prodY t.2 y
  delta := cutMon k
  target := Shift.mon l
  shift z y := by
    rw [eval_eq_dot hp, eval_eq_dot hp, eval_cut_shift hp, Bool.xor_comm]
    exact e z y

/-- 一个已证明有效的代数恒等式所需的全部数据。 -/
structure Identity (j : Nat) where
  l : List Nat
  width : l.length = Shift.width j
  poly : Shift.Expr
  valid : Shift.Valid (Shift.indexBound j) (2^j) j poly
  shift : ∀ z y, (Shift.eval poly z (Shift.shift z y) ^^ Shift.eval poly z y) = Shift.mon l z

def Identity.formula {j : Nat} (a : Identity j) := fromExpr a.l a.valid a.shift

end DPF.Coordinates
