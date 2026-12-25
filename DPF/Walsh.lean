import DPF.Sampler

/-!
Walsh transform over the Boolean cube. The sums are unnormalised and use
exact rationals. Shifts form a list and may repeat. We derive the MSE
condition for Sampler.Round from the character bias of the list.
-/
namespace DPF.Walsh
open DPF.Sampler

variable {α β : Type}

theorem total_mapped (l : List α) (f : α → β) (g : β → Rat) :
    total (l.map f) g = total l (fun a => g (f a)) := by
  simp [total, Function.comp_def]

theorem total_congr (l : List α) (f g : α → Rat) (h : ∀ z, f z = g z) :
    total l f = total l g := by rw [funext h]

theorem total_add (l : List α) (f g : α → Rat) :
    total l (fun z => f z + g z) = total l f + total l g := by
  induction l with
  | nil => simp [total]; grind
  | cons a l ih => simp only [total,List.map_cons,List.sum_cons] at *; grind

theorem total_mul (l : List α) (a : Rat) (f : α → Rat) :
    a * total l f = total l (fun z => a * f z) := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp only [total,List.map_cons,List.sum_cons] at *; grind

theorem total_const (l : List α) (a : Rat) : total l (fun _ => a) = l.length*a := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *
    grind

theorem total_le (l : List α) (f g : α → Rat) (h : ∀ z, f z ≤ g z) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    have := h a
    simp only [total,List.map_cons,List.sum_cons] at *
    grind

theorem total_swap (l : List α) (m : List β) (f : α → β → Rat) :
    total l (fun a => total m (f a)) = total m (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil => simp only [total, List.map_nil, List.sum_nil]; exact (by
      simpa [total] using (total_const m 0).symm)
  | cons a l ih =>
    have hc (F : α → Rat) : total (a::l) F = F a + total l F := rfl
    simp only [hc]
    rw [ih, total_add m]

inductive Cube : Nat → Type
  | pt : Cube 0
  | bit : Bool → Cube n → Cube (n+1)

open Cube
variable {n : Nat}

def nodes : (n : Nat) → List (Cube n)
  | 0 => [pt]
  | n+1 => (nodes n).map (bit false) ++ (nodes n).map (bit true)

theorem nodes_size (n : Nat) : (nodes n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nodes, ih, Nat.pow_succ, Nat.mul_two]

theorem split (f : Cube (n+1) → Rat) :
    total (nodes (n+1)) f =
    total (nodes n) (fun a => f (bit false a)) +
    total (nodes n) (fun a => f (bit true a)) := by
  simp [total, nodes, List.sum_append, Function.comp_def]

def origin : (n : Nat) → Cube n
  | 0 => pt
  | n+1 => bit false (origin n)

def shift : {n : Nat} → Cube n → Cube n → Cube n
  | 0, pt, pt => pt
  | _+1, bit a u, bit b v => bit (a ^^ b) (shift u v)

def sign : {n : Nat} → Cube n → Cube n → Rat
  | 0, pt, pt => 1
  | _+1, bit a u, bit b v => if a && b then -(sign u v) else sign u v

theorem sign_origin (z : Cube n) : sign (origin n) z = 1 := by
  induction z with
  | pt => rfl
  | bit a z ih => simp [origin,sign,ih]

theorem sign_shift (w u z : Cube n) : sign w (shift z u) = sign w z * sign w u := by
  induction w with
  | pt => cases u; cases z; simp [shift,sign]
  | bit a w ih =>
    cases z with | bit b z =>
      cases u with | bit c u =>
        cases a <;> cases b <;> cases c <;> simp [sign,shift,ih] <;> grind

theorem cancel_shift (u z : Cube n) : shift (shift z u) u = z := by
  induction u with
  | pt => cases z; rfl
  | bit a u ih =>
    cases z with | bit b z =>
      cases a <;> cases b <;> simp [shift,ih]

theorem translate (u : Cube n) (f : Cube n → Rat) :
    total (nodes n) (fun z => f (shift z u)) = total (nodes n) f := by
  induction u with
  | pt => rfl
  | bit a u ih =>
    rw [split, split f]
    cases a <;> simp only [shift, Bool.false_xor, Bool.true_xor, Bool.not_true,
      Bool.not_false]
    · rw [ih (fun z => f (bit false z)), ih (fun z => f (bit true z))]
    · rw [ih (fun z => f (bit true z)), ih (fun z => f (bit false z)), Rat.add_comm]

def W (f : Cube n → Rat) (w : Cube n) :=
  total (nodes n) (fun z => sign w z * f z)

theorem W_zero (f : Cube n → Rat) : W f (origin n) = total (nodes n) f := by
  simp [W, sign_origin]

theorem W_translate (u w : Cube n) (f : Cube n → Rat) :
    W (fun z => f (shift z u)) w = sign w u * W f w := by
  unfold W
  rw [← translate u (fun z => sign w z * f (shift z u)), total_mul]
  apply total_congr
  intro z
  rw [cancel_shift, sign_shift]
  grind

theorem W_low (f : Cube (n+1) → Rat) (w : Cube n) :
    W f (bit false w) = W (fun z => f (bit false z)) w + W (fun z => f (bit true z)) w := by
  unfold W
  rw [split]
  simp only [sign, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem W_high (f : Cube (n+1) → Rat) (w : Cube n) :
    W f (bit true w) = W (fun z => f (bit false z)) w - W (fun z => f (bit true z)) w := by
  unfold W
  rw [split]
  simp only [sign, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  have hc (a b : Rat) : a-b = a+(-1)*b := by grind
  rw [hc, total_mul]
  congr 1
  apply total_congr
  intro z
  grind

def energy (f : Cube n → Rat) := total (nodes n) (fun z => f z * f z)

theorem parseval (f : Cube n → Rat) : energy (W f) = (nodes n).length * energy f := by
  induction n with
  | zero => simp [energy, W, nodes, total, sign]; grind
  | succ n ih =>
    let a := fun z => f (bit false z)
    let b := fun z => f (bit true z)
    have h₁ := ih a
    have h₂ := ih b
    have ht : energy (W f) = 2*(energy (W a)+energy (W b)) := by
      unfold energy
      rw [split, ← total_add, ← total_add, total_mul]
      apply total_congr
      intro w
      rw [W_low, W_high]
      unfold a b
      grind
    have hi : energy f = energy a+energy b := split (fun z => f z*f z)
    have hn : (nodes (n+1)).length = (nodes n).length + (nodes n).length := by
      simp [nodes]
    rw [ht, h₁, h₂, hi, hn, Rat.natCast_add]
    grind

def Biased (us : List (Cube n)) (e : Rat) : Prop :=
  ∀ w, w ≠ origin n →
    -(us.length*e) ≤ total us (sign w) ∧ total us (sign w) ≤ us.length*e

/-- The hats of the centred function and its smoothed version are related
by the Fourier coefficient of the shift multiset. -/
theorem W_smooth (us : List (Cube n)) (a b : Cube n → Rat)
    (hs : ∀ z, us.length * b z = total us (fun u => a (shift z u))) (w : Cube n) :
    us.length * W b w = total us (sign w) * W a w := by
  calc
    _ = total (nodes n) (fun z => total us (fun u => sign w z * a (shift z u))) := by
      rw [W, total_mul]
      apply total_congr
      intro z
      rw [← total_mul, ← hs]
      grind
    _ = total us (fun u => W (fun z => a (shift z u)) w) :=
      total_swap (nodes n) us (fun z u => sign w z * a (shift z u))
    _ = _ := by
      rw [Rat.mul_comm (total us _), total_mul]
      apply total_congr
      intro u
      rw [W_translate, Rat.mul_comm]

private theorem sq_nonneg (x : Rat) : 0 ≤ x*x := by
  rcases Rat.le_total (a := 0) (b := x) with hx | hx
  · exact Rat.mul_nonneg hx hx
  · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind)
    grind

private theorem scaled_sq {r e m a b : Rat}
    (hr : 0 < r) (heq : r*b = m*a)
    (hm : -(r*e) ≤ m ∧ m ≤ r*e) : b*b ≤ (e*e)*(a*a) := by
  have h₁ := Rat.mul_nonneg (show 0 ≤ r*e - m by grind) (show 0 ≤ r*e + m by grind)
  have h₂ := Rat.mul_nonneg h₁ (sq_nonneg a)
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos hr hr)
  have h₃ : r*r*(b*b) = m*m*(a*a) := by
    rw [show r*r*(b*b) = (r*b)*(r*b) by grind, heq]; grind
  rw [h₃]
  grind

theorem contraction {us : List (Cube n)} {e : Rat} (hu : 0 < us.length)
    (bias : Biased us e) (a b : Cube n → Rat)
    (hc : total (nodes n) a = 0)
    (hs : ∀ z, us.length * b z = total us (fun u => a (shift z u))) :
    energy b ≤ e*e*energy a := by
  have hr := Rat.natCast_pos.mpr hu
  have ht : energy (W b) ≤ e*e*energy (W a) := by
    unfold energy
    rw [total_mul]
    apply total_le
    intro w
    have hh := W_smooth us a b hs w
    by_cases h : w = origin n
    · rw [h, W_zero a, hc] at hh
      have h₁ : W b (origin n) ≤ 0 := by
        apply Rat.le_of_mul_le_mul_left _ hr; grind
      have h₂ : 0 ≤ W b (origin n) := by
        apply Rat.le_of_mul_le_mul_left _ hr; grind
      have hz : W b (origin n) = 0 := by grind
      rw [h, hz, W_zero a, hc]; grind
    · exact scaled_sq hr hh (bias w h)
  rw [parseval, parseval] at ht
  have hn : 0 < (nodes n).length := by rw [nodes_size]; exact Nat.pow_pos (by decide)
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hn)
  grind

/-- Mean-square error for the exact node list. The hypothesis on g merely
defines each neighbour frequency by its unnormalised count. -/
theorem mse {us : List (Cube n)} {e x : Rat} (hu : 0 < us.length)
    (bias : Biased us e) (f : Cube n → Bool) (g : Cube n → Rat)
    (hf : total (nodes n) (fun z => flag (f z)) = (nodes n).length*x)
    (hg : ∀ z, us.length * g z = total us (fun u => flag (f (shift z u)))) :
    total (nodes n) (fun z => (g z-x)*(g z-x)) ≤ (nodes n).length*e*e := by
  let a := fun z => flag (f z)-x
  let b := fun z => g z-x
  have hc : total (nodes n) a = 0 := by
    have ht := total_add (nodes n) a (fun _ => x)
    have he : (fun z => a z+x) = (fun z => flag (f z)) := by
      funext z; unfold a; grind
    rw [he, hf, total_const] at ht
    grind
  have hs (z : Cube n) : us.length*b z = total us (fun u => a (shift z u)) := by
    have ht := total_add us (fun u => a (shift z u)) (fun _ => x)
    have he : (fun u => a (shift z u)+x) = (fun u => flag (f (shift z u))) := by
      funext u; unfold a; grind
    rw [he, ← hg, total_const] at ht
    unfold b
    grind
  have ht := contraction hu bias a b hc hs
  have ha : energy a ≤ (nodes n).length := by
    have hz : total (nodes n) (fun z => a z*a z) + (nodes n).length*(x*x) =
        total (nodes n) (fun z => flag (f z)) := by
      rw [← total_const, ← total_add]
      have hv : total (nodes n) (fun z => flag (f z)-2*x*a z)
          = total (nodes n) (fun z => flag (f z)) := by
        have hw := total_add (nodes n) (fun z => flag (f z)-2*x*a z) (fun z => 2*x*a z)
        have hz' : (fun z => flag (f z)-2*x*a z+2*x*a z) = (fun z => flag (f z)) := by
          funext z; grind
        rw [hz', ← total_mul, hc] at hw
        grind
      rw [← hv]
      apply total_congr
      intro z
      unfold a
      cases f z <;> simp only [flag] <;> grind
    have hm : total (nodes n) (fun z => flag (f z)) ≤ (nodes n).length := by
      have hi := total_le (nodes n) (fun z => flag (f z)) (fun _ => 1)
        (by intro z; cases f z <;> simp only [flag] <;> decide)
      rw [total_const] at hi; grind
    have hp := Rat.mul_nonneg (Rat.natCast_nonneg (a := (nodes n).length)) (sq_nonneg x)
    unfold energy; grind
  have h₂ := Rat.mul_le_mul_of_nonneg_left ha (sq_nonneg e)
  change energy b ≤ _
  grind

def vote (x y z : Bool) := (x && y) || (x && z) || (y && z)

private theorem pair_frequency (us : List α) (v : α → Bool) (g : Rat)
    (hg : us.length * g = total us (fun u => flag (v u))) (b : Bool) :
    total us (fun u => total us (fun w => flag (vote b (v u) (v w)))) =
    (us.length : Rat) * us.length * maj b g := by
  let t := fun u => flag (v u)
  have hp : total us (fun u => total us (fun w => t u*t w)) =
      (us.length : Rat)*us.length*(g*g) := by
    have hi (u : α) : total us (fun w => t u*t w) = total us t * t u := by
      rw [← total_mul, Rat.mul_comm]
    simp only [hi]
    rw [← total_mul]
    change us.length * g = total us t at hg
    rw [← hg]; grind
  cases b with
  | false =>
    rw [maj, ← hp]
    apply total_congr
    intro u
    apply total_congr
    intro w
    unfold t
    cases v u <;> cases v w <;> simp [flag,vote] <;> grind
  | true =>
    have hi (u : α) :
        total us (fun w => flag (vote true (v u) (v w))) +
        total us (fun w => t u * t w) =
        (us.length : Rat)*t u + total us t := by
      rw [← total_const, ← total_add, ← total_add]
      apply total_congr
      intro w
      unfold t
      cases v u <;> cases v w <;> simp [flag,vote] <;> grind
    have hm :
        total us (fun u => total us (fun w => flag (vote true (v u) (v w)))) +
        total us (fun u => total us (fun w => t u * t w)) =
        total us (fun u => (us.length : Rat)*t u + total us t) := by
      rw [← total_add]
      exact total_congr _ _ _ hi
    rw [hp, total_add, ← total_mul, total_const] at hm
    change us.length * g = total us t at hg
    rw [← hg] at hm
    rw [maj]
    grind

def badCount (us : List (Cube n)) (f : Cube n → Bool) :=
  total (nodes n) (fun z => total us (fun u => total us
    (fun v => flag (vote (f z) (f (shift z u)) (f (shift z v))))))

private theorem cancel {a b c : Rat} (hc : 0 < c) (h : c*a = c*b) : a = b :=
  Rat.le_antisymm (Rat.le_of_mul_le_mul_left (by rw [h]; exact Rat.le_refl) hc)
    (Rat.le_of_mul_le_mul_left (by rw [h]; exact Rat.le_refl) hc)

/-- The exact count over all z,u,v constructs a Sampler.Round. Its only
nondefinitional premise beyond that count and the input count is bias. -/
def round {us : List (Cube n)} {e x y : Rat}
    (hu : 0 < us.length) (bias : Biased us e) (f : Cube n → Bool)
    (hx : total (nodes n) (fun z => flag (f z)) = (nodes n).length*x)
    (hy : badCount us f = (us.length:Rat)*us.length*(nodes n).length*y) :
    Round x y e := by
  let g := fun z => total us (fun u => flag (f (shift z u))) / (us.length:Rat)
  have hp := Rat.natCast_pos.mpr hu
  have hg (z : Cube n) : us.length*g z = total us (fun u => flag (f (shift z u))) := by
    unfold g
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (by grind)
  have hr (z : Cube n) : 0 ≤ g z ∧ g z ≤ 1 := by
    have hlo := total_le us (fun _ => 0) (fun u => flag (f (shift z u)))
      (by intro u; cases f (shift z u) <;> simp only [flag] <;> decide)
    have hhi := total_le us (fun u => flag (f (shift z u))) (fun _ => 1)
      (by intro u; cases f (shift z u) <;> simp only [flag] <;> decide)
    rw [total_const, ← hg] at hlo hhi
    constructor <;> apply Rat.le_of_mul_le_mul_left _ hp <;> grind
  let row := fun z => Row.mk (f z) (g z) (hr z).1 (hr z).2
  refine ⟨(nodes n).map row, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map, nodes_size]; exact Nat.pow_pos (by decide)
  · rw [List.length_map, total_mapped]; exact hx
  · rw [List.length_map, total_mapped]
    apply cancel (Rat.mul_pos hp hp)
    rw [total_mul, ← Rat.mul_assoc ((us.length:Rat)*us.length) _ y, ← hy]
    apply total_congr
    intro z
    exact (pair_frequency us (fun u => f (shift z u)) (g z) (hg z) (f z)).symm
  · rw [List.length_map, total_mapped]
    exact mse hu bias f g hx hg

end DPF.Walsh
