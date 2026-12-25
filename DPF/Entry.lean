import DPF.Pack
import DPF.Forms
import DPF.Shift
import DPF.Size

namespace DPF
open Gate

theorem hasIdentity (j : Nat) :
    ∃ h : Coordinates.Identity j, h.l = List.range (Shift.width j) := by
  obtain ⟨p,h,e⟩ := Shift.tower j (List.range (Shift.width j)) (List.length_range)
  exact ⟨⟨_, List.length_range, p, h,e⟩,rfl⟩

/-- A secret is represented by its digits. A block of several bits can
    be used as one digit. We give all one-hot coordinates in that block. -/
structure Digits (U X D M : Type) where
  order : List D
  alphabet : List M
  complete : ∀ m, m ∈ alphabet
  val : U → D → M
  test : X → D → M
  injective : ∀ u v, (∀ i ∈ order, val u i = val v i) → u = v

namespace Digits
variable {U X D M : Type} [DecidableEq M] (d : Digits U X D M)

def bit (i : D) (m : M) := fun u => decide (d.val u i = m)

def coords := d.order.flatMap fun i => d.alphabet.map (d.bit i)

theorem mem (i : D) (hi : i ∈ d.order) (m : M) : d.bit i m ∈ d.coords :=
  List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨m,d.complete m,rfl⟩⟩

theorem separates : Separates d.coords := by
  intro u v h
  apply d.injective
  intro i hi
  have a := h _ (d.mem i hi (d.val v i))
  simpa [bit] using a

theorem length : d.coords.length = d.order.length * d.alphabet.length := by
  unfold coords
  generalize d.order = os
  induction os <;> simp_all [Nat.succ_mul,Nat.add_comm]

def equal (u : U) (x : X) :=
  d.order.all (fun i => decide (d.val u i = d.test x i))

theorem fits {j : Nat} (h : d.order.length ≤ Shift.width j) (x : X) :
    Coordinates.Fits d.coords j (fun u => d.equal u x) := by
  let f := fun i => d.bit i (d.test x i)
  have aux (os : List D) (u : U) :
      Coordinates.times (os.map f) u =
        os.all (fun i => decide (d.val u i = d.test x i)) := by
    induction os <;> simp [Coordinates.times, f, bit, *]
  have e : (fun u => d.equal u x) = Coordinates.times (d.order.map f) :=
    funext fun u => (aux d.order u).symm
  rw [e]
  refine .term _ (by simpa) ?_
  intro g hg
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  exact (Coordinates.Poly.atom (d.mem i hi _)).up (by decide)

end Digits

variable {A U X P : Type}

def plain (is : List A) (hi : ∀ i, i ∈ is) : Digits (Bits A) (Bits A) A Bool where
  order := is
  alphabet := [false,true]
  complete := by intro b; cases b <;> simp
  val u := u
  test x := x
  injective _ _ h := funext fun i => h i (hi i)

theorem plain_eq [DecidableEq (Bits A)] (is : List A) (hi : ∀ i, i ∈ is) :
    (plain is hi).equal = select := by
  funext u x
  apply Bool.eq_iff_iff.mpr
  simp only [Digits.equal, plain, List.all_eq_true, decide_eq_true_iff, select]
  exact ⟨fun h => (funext fun a => of_decide_eq_true (h a (hi a))).symm, by rintro rfl i _; simp⟩

def roles : List (Fin 3) := [0,1,2]

theorem roles_all (i : Fin 3) : i ∈ roles := by
  have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  simpa [roles] using e

def Layout.level : Layout P → Nat → Prop
  | .leaf _, h => h = 0
  | .node c, h => ∃ k, h = k+1 ∧ ∀ i, (c i).level k

def Layout.load [DecidableEq P] (p : P) : Layout P → Nat
  | .leaf q => if p = q then 1 else 0
  | .node c => budget roles (fun i => (c i).load p)

def Price (v e h : Nat) := 2 ^ (2 ^ (e + h * (4*v+7)))

theorem price_succ (v e h : Nat) : Price v e (h+1) = Price v (e+(4*v+7)) h := by
  unfold Price
  rw [Nat.succ_mul, Nat.add_comm (h*_), ← Nat.add_assoc]

theorem shift_width (j : Nat) : Shift.width j + 1 = 2^(j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Shift.width, Nat.pow_succ _ (j+1), ← ih]
    omega

/-- If each digit uses at most J³ raw bits, widening the alphabet only
    changes the additive term on the double logarithmic scale. -/
theorem block_bound {n m j v : Nat} (w : n ≤ Shift.width j)
    (a : m ≤ 2^(j^3)) (hj : j+1 ≤ 2^v) : Size.Bound (n*m) (3*v+1) := by
  have hb : n+1 ≤ 2^(j+1) := (shift_width j) ▸ Nat.add_le_add_right w 1
  have h : j+1 + j^3 ≤ 2^(3*v+1) := by
    have h1 : j+1 ≤ 2^(3*v) := Nat.le_trans hj (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : j^3 ≤ 2^(3*v) := by
      rw [Nat.mul_comm 3 v, Nat.pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    rw [Nat.pow_succ 2 (3*v)]; omega
  have pos : 1 ≤ 2^(j^3) := Nat.pow_pos (by decide)
  calc
    _ ≤ (n+1)*2^(j^3) := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ a) pos
    _ ≤ 2^(j+1)*2^(j^3) := Nat.mul_le_mul_right _ hb
    _ ≤ _ := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) h

end DPF
