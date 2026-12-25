import DPF.Five

/-!
无需编码的直接构造。每方计入其实际持有的全部叶子。先给出关于任意深度
h 的定量结论，再把 h = O((log p)^2) 代入。
-/
namespace DPF.Direct
open Size
variable {P : Type} [DecidableEq P]

theorem leaves {t : DPF.Layout P} {h : Nat} (ht : t.fitsDepth h) (p : P) :
    t.load p ≤ 3^h := by
  induction t generalizing h with
  | leaf q =>
    have e : 1 ≤ 3^h := Nat.pow_pos (by decide)
    by_cases he : p = q <;> simp [Layout.load, he, e]
  | node c ih =>
    cases h with
    | zero => exact False.elim ht
    | succ h =>
      have b := fun i => ih i (ht i)
      simp only [Layout.load, budget, roles, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.pow_succ 3 h]
      have h0 := b 0
      have h1 := b 1
      have h2 := b 2
      omega

theorem owners (ps : List P) (hd : ps.Nodup) (hs : ∀ i, i ∈ ps) (t : DPF.Layout P) :
    t.covered ps := by
  induction t with
  | leaf i => exact hd.count_of_mem (hs i)
  | node _ ih => exact ih

def price (N h : Nat) := 3^h * Price (V N+2) (3*(V N+2)+1) h

theorem direct (ps : List P) (hd : ps.Nodup) (hs : ∀ i, i ∈ ps)
    {N h t : Nat} (tree : DPF.Layout P) (depth : tree.fitsDepth h)
    (safe : ∀ B : P → Bool, (ps.filter B).length ≤ t → tree.bad B = false)
    (hj : 2*h ≤ U N + 6) :
    ∃ d : Scheme P (Fin N × Bool) (Fin N), IsDPF ps t (price N h) d := by
  let j := U N + 6
  let v := V N + 2
  have w : (Five.digits N).order.length ≤ Shift.width j := by
    change (List.range (N.log2+1)).length ≤ _
    rw [List.length_range]
    have h : N.log2 < 2^(U N + 1) := Nat.lt_log2_self
    have e := shift_width j
    unfold j at e
    rw [show U N + 6 + 1 = U N + 1 + 6 by omega, Nat.pow_add 2 (U N+1) 6] at e
    unfold j
    omega
  have a : (Five.digits N).alphabet.length ≤ 2^(j^3) :=
    Nat.pow_le_pow_right (n := 2) (by decide)
        (show 1 ≤ j^3 from Nat.pow_pos (by unfold j; omega))
  have hv : j+1 ≤ 2^v := by
    have he : U N < 2^((U N).log2+1) := Nat.lt_log2_self
    unfold v V j
    rw [show (U N).log2 + 2 + 2 = (U N).log2 + 1 + 3 by omega, Nat.pow_add 2 _ 3]
    omega
  obtain ⟨d, uniform, lengths⟩ :=
    digitsPlan (Five.digits N) tree depth w a hj hv
  refine ⟨d.compile.pull address,uniform,?_,?_,?_⟩
  · intro u r x
    exact (d.correct ps (owners ps hd hs tree) (address u) r x).trans
      (Five.equal_point N u x)
  · intro B h u v
    exact d.private_tree B (safe B h) (address u) (address v)
  · intro p
    exact (lengths p).more (Nat.mul_le_mul_right _ (leaves depth p))

def exponent (v h : Nat) := 3*(v+2)+2 + h*(4*(v+2)+7)

theorem price_bound (N h : Nat) :
    price N h ≤ 2^(2^(exponent (V N) h)) := by
  let e := 3*(V N+2)+1 + h*(4*(V N+2)+7)
  have hle : 2*h ≤ e := by
    have a := Nat.mul_le_mul_left h (show 2 ≤ 4*(V N+2)+7 by omega)
    rw [Nat.mul_comm h 2] at a
    unfold e; omega
  have h₁ : 3^h ≤ 2^(2^e) := by
    calc
      _ ≤ (2^2)^h := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := by
        rw [← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (Nat.le_trans hle (Nat.le_of_lt Nat.lt_two_pow_self))
  have h₂ : Price (V N+2) (3*(V N+2)+1) h = 2^(2^e) := rfl
  unfold price
  rw [h₂]
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₁)
  rw [← Nat.pow_add, ← Nat.mul_two, ← Nat.pow_succ,
      show e.succ = exponent (V N) h by unfold e exponent; omega]
  exact Nat.le_refl _

theorem overhead {N h n : Nat} (hs : 4 ≤ N) (hb : exponent (V N) h + n ≤ U N) :
    2*h ≤ U N + 6 ∧ price N h ^ n ≤ N := by
  constructor
  · have a := Nat.mul_le_mul_left h (show 2 ≤ 4*(V N+2)+7 by omega)
    rw [Nat.mul_comm h 2] at a
    unfold exponent at hb; omega
  · have he := (Size.scale hs).1
    refine Nat.le_trans (Nat.pow_le_pow_left (price_bound N h) _) ?_
    rw [← Nat.pow_mul]
    refine Nat.le_trans (Nat.pow_le_pow_right (by decide) ?_) he
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)) ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) hb

/-- A uniform, discrete proof that v^3 = o(2^v). -/
theorem cubic {v k : Nat} (hv : 4*(500*k+4) ≤ v) : 4*(k*(v*v*v)) ≤ 2^v := by
  let w := v / 4
  have hw : 500*k ≤ w := by unfold w; omega
  have ht : 4*w ≤ v := by unfold w; omega
  have hz : v ≤ 5*w := by unfold w; omega
  have hp : w ≤ 2^w := Nat.le_of_lt Nat.lt_two_pow_self
  calc
    _ ≤ 4*(k*((5*w)*(5*w)*(5*w))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.mul_le_mul hz hz) hz))
    _ = (4*5*5*5)*k*(w*w*w) := by ac_rfl
    _ ≤ w*(w*w*w) := Nat.mul_le_mul_right _ hw
    _ ≤ 2^w*(2^w*2^w*2^w) := Nat.mul_le_mul hp (Nat.mul_le_mul (Nat.mul_le_mul hp hp) hp)
    _ = 2^(4*w) := by rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ht

theorem ratio (k n : Nat) :
    ∃ N₀ : Nat, ∀ N, N₀ ≤ N → ∀ h, h ≤ k*(V N*V N) →
      2*h ≤ U N+6 ∧ price N h ^ n ≤ N := by
  let b := 11 + 19*k + n
  let q := 4*(500*b+4)
  refine ⟨max 4 (2^(2^(2^q))), ?_⟩
  intro N hn h hh
  have hS : 4 ≤ N := Nat.le_trans (Nat.le_max_left _ _) hn
  have hbig : 2^(2^(2^q)) ≤ N := Nat.le_trans (Nat.le_max_right _ _) hn
  have hs' := (Nat.le_log2 (show N ≠ 0 by omega)).2 hbig
  have hq₁ : 0 < 2^q := Nat.pow_pos (by decide)
  have hq₂ : 0 < 2^(2^q) := Nat.pow_pos (by decide)
  have hu : 2^q ≤ U N := (Nat.le_log2 (show N.log2 ≠ 0 by omega)).2 hs'
  have hq := (Nat.le_log2 (show U N ≠ 0 by omega)).2 hu
  have hv : q ≤ V N := by unfold V; omega
  have h₁ := cubic hv
  have h₂ := (Size.scale hS).2.1
  have h₃ : 1 ≤ V N := by unfold V; omega
  have h₄ : V N ≤ V N*V N := by simpa using Nat.mul_le_mul_left (V N) h₃
  have h₅ : V N*V N ≤ V N*V N*V N := by simpa using Nat.mul_le_mul_left (V N*V N) h₃
  have h₆ : h*(4*(V N+2)+7) ≤ 19*k*(V N*V N*V N) := by
    calc
      _ ≤ k*(V N*V N)*(19*V N) := Nat.mul_le_mul hh (by omega)
      _ = _ := by ac_rfl
  have h₇ : n ≤ n*(V N*V N*V N) := by
    simpa using Nat.mul_le_mul_left n (show 1 ≤ V N*V N*V N by omega)
  unfold b at h₁
  rw [Nat.add_mul (11+_) n, Nat.add_mul 11 _] at h₁
  apply overhead hS
  unfold exponent
  omega

end DPF.Direct
