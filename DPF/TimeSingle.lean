import DPF.TimeTree
import DPF.TimeScale
import DPF.Batch

/-!
# Online costs for a single tree under a strict honest majority

The layout height depends on the public upper bound on the number of
parties. Each address is a short tuple of large digits. Testing equality
therefore takes just one product of coordinates at the root. This keeps
the explicit formula expansion affordable at all lower levels.
-/
namespace DPF.Time
open Size

/-- A common bound on one leaf's key length and on every split dictionary. -/
def singleCap (C N : Nat) : Nat :=
  2^(2^(level N + (128+11*(4*C+5)) * (V N*V N)))

/-- All keys are padded to the same size, including across party counts. -/
def singleBits (C N : Nat) : Nat := singleCap C N ^ 2

private def height (C N : Nat) := 4*(C*V N+1)+1

private theorem exp_mono {x y : Nat} (h : x ≤ y) : 2^x ≤ 2^y :=
  Nat.pow_le_pow_right (by decide) h

private theorem larger (C N : Nat) : cap N ≤ singleCap C N :=
  exp_mono (exp_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))

private theorem positive (C N : Nat) : 2 ≤ singleCap C N :=
  exp_mono (show 1 ≤ 2^(level N + (128+11*(4*C+5)) * (V N*V N)) from Nat.pow_pos (by decide))

private theorem height_bound (C N : Nat) : height C N ≤ (4*C+5)*V N := by
  have hv : 2 ≤ V N := by unfold V; omega
  unfold height
  rw [Nat.add_mul, Nat.mul_assoc 4]
  omega

private theorem price_bound (C N : Nat) :
    Price (V N) (start N) (height C N) ≤ singleCap C N := by
  have hv : 2 ≤ V N := by unfold V; omega
  have hsq : 2 ≤ V N*V N := Nat.le_trans hv
    (by simpa using Nat.mul_le_mul_left (V N) (show 1 ≤ V N by omega))
  have h : height C N * (4*V N+7) ≤ 11*(4*C+5)*(V N*V N) := by
    calc
      _ ≤ (4*C+5)*V N*(11*V N) := Nat.mul_le_mul (height_bound C N) (by omega)
      _ = _ := by ac_rfl
  unfold Price start singleCap
  rw [Nat.add_mul 128]
  exact exp_mono (exp_mono (by omega))

/-- The exponent covers key size to an arbitrary fixed power, plus the
cost of fully expanding the formulas down all levels of the tree. -/
private theorem scale (C n : Nat) :
    ∃ N₀ : Nat, ∀ N, N₀ ≤ N → 4 ≤ N ∧ 2*height C N ≤ level N ∧
      (singleCap C N)^(20*height C N+10+2*n) ≤ N := by
  let L := 128+11*(4*C+5)
  obtain ⟨s₀, large⟩ := spare (2*(L+20*(4*C+5)+10+2*n))
  refine ⟨s₀, ?_⟩
  intro N hs
  obtain ⟨base, huge⟩ := large N hs
  have hv : 2 ≤ V N := by unfold V; omega
  have hsq : V N ≤ V N*V N := by
    simpa using Nat.mul_le_mul_left (V N) (show 1 ≤ V N by omega)
  have hz := Nat.le_trans (height_bound C N) (Nat.mul_le_mul_left _ hsq)
  have hn : 2*n ≤ 2*n*(V N*V N) := by
    simpa using Nat.mul_le_mul_left (2*n) (show 1 ≤ V N*V N by omega)
  rw [Nat.mul_assoc 2, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 20] at huge
  have hpay : level N + L*(V N*V N) + (20*height C N+10+2*n) ≤ U N := by
    unfold level
    omega
  refine ⟨base, by unfold level; omega, ?_⟩
  unfold singleCap
  rw [← Nat.pow_mul]
  apply Nat.le_trans _ (Size.scale base).1
  apply exp_mono
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self))
    (by rw [← Nat.pow_add]; exact exp_mono hpay)

private theorem load {C N : Nat} (fit : 2*height C N ≤ level N) :
    3^height C N ≤ singleCap C N := by
  calc
    _ ≤ (2^2)^height C N := Nat.pow_le_pow_left (by decide) _
    _ ≤ 2^level N := by rw [← Nat.pow_mul]; exact exp_mono fit
    _ ≤ singleCap C N := exp_mono (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (exp_mono (Nat.le_add_right _ _)))

/-- One extra position is reserved for zero payloads. Each digit of the
chosen position is represented by all its one-hot indicator bits. -/
private theorem root {N : Nat} (facts : Facts N 0) :
    ∃ b : List (Option (Fin N) → Bool), Separates b ∧
      Size.Bound b.length (start N) ∧
      ∀ x : Fin N, Coordinates.Terms b 3 (level N) 1 (fun u => decide (u = some x)) := by
  have pos : 0 < letters N := Nat.pow_pos (by decide)
  have enough (u : Option (Fin N)) :
      DigitBounds.number u < (letters N)^(digits N) := by
    apply Nat.lt_of_le_of_lt _ facts.capacity
    cases u <;> simp only [DigitBounds.number] <;> omega
  let code := fun u : Option (Fin N) => DigitBounds.digits
    (letters N) pos (digits N) (DigitBounds.number u)
  let d : Digits (Option (Fin N)) (Fin N) (Fin (digits N)) (Fin (letters N)) := {
    order := List.finRange (digits N)
    alphabet := List.finRange (letters N)
    complete := List.mem_finRange
    val := code
    test := fun x => code (some x)
    injective := by
      intro u v h
      exact DigitBounds.number_inj _ _ (DigitBounds.digits_inj _ pos _ _ _
        (enough u) (enough v) (funext fun i => h i (List.mem_finRange _))) }
  refine ⟨d.coords, d.separates, ?_, ?_⟩
  · rw [d.length]
    simp only [d, List.length_finRange]
    exact facts.root.mono (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) (Nat.le_refl _)
  · intro x
    let f := fun i => d.bit i (d.test x i)
    have prod (os : List (Fin (digits N))) (u : Option (Fin N)) :
        Coordinates.times (os.map f) u = os.all (fun i => decide (d.val u i = d.test x i)) := by
      induction os <;> simp [Coordinates.times, f, Digits.bit, *]
    have eq : (fun u => decide (u = some x)) = Coordinates.times (d.order.map f) := by
      funext u
      rw [prod]
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true, decide_eq_true_iff]
      constructor
      · rintro rfl i _
        exact decide_eq_true rfl
      · intro h
        exact d.injective _ _ (fun i hi => of_decide_eq_true (h i hi))
    rw [eq]
    refine .term _ ?_ ?_
    · rw [List.length_map]
      simpa only [d, digits, List.length_finRange] using Coordinates.pow_le_width (level N)
    · intro g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      exact (Coordinates.Poly.atom (d.mem i hi _)).up (by decide)

/-- Fix the secret before evaluating the generator formulas. -/
private def atAddress {N p n b : Nat}
    (s : Scheme (Fin p) (Option (Fin N)) (Fin N))
    {B : (Option (Fin N) → Bool) → Prop}
    (prog : Program s B (fun _ => b) n n) :
    Program (s.pull address) (fun _ => True) (fun _ => b) n n where
  coin := prog.coin
  key := prog.key
  size := prog.size
  sep := prog.sep
  emit := by
    intro i g hg
    refine (prog.emit i g hg).rename (fun t : (Fin N × Bool) × s.Coins =>
      (address t.1, t.2)) ?_
    intro a ha
    rcases ha with ⟨f, _, rfl⟩ | ⟨r, rfl⟩
    · exact .inl ⟨fun u => f (address u), trivial, rfl⟩
    · exact .inr ⟨r,rfl⟩
  run := prog.run
  tape := prog.tape

/-- Single-tree construction for any fixed power of log log N. The
per-party bit budget is independent of the test exponent n, the party
count p, and the threshold t. The online bound covers the generator,
one local evaluation, and the complete table of Boolean formulas. -/
theorem single (C n : Nat) :
    ∃ N₀ : Nat, ∀ N, N₀ ≤ N → (singleBits C N)^n ≤ N ∧
      ∀ p t : Nat, 2*t < p → p ≤ (U N+1)^C →
        RunsIn N p t (singleBits C N) (N^14) := by
  obtain ⟨s₀, big⟩ := scale C n
  obtain ⟨s₁, ready⟩ := eventually
  refine ⟨max s₀ s₁, ?_⟩
  intro N hN
  obtain ⟨base, fit, small⟩ := big N (by omega)
  have facts := ready N (by omega) 0 (Nat.zero_le _)
  have pos := positive C N
  have above : 0 < singleCap C N := by omega
  have key : singleBits C N ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_right above (by omega : 2 ≤ 20*height C N+10+2*n)) small
  constructor
  · rw [singleBits, ← Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right above (by omega)) small
  intro p t ht hp
  have count := Nat.le_trans (Nat.le_succ _) (Direct.scale_parties base hp)
  have hpN : p ≤ N := by
    apply Nat.le_trans count
    apply Nat.le_trans _ (Size.scale base).1
    apply exp_mono
    apply Nat.le_trans _ (Nat.le_of_lt Nat.lt_two_pow_self)
    unfold height level at fit
    omega
  apply batch (Nat.le_refl N) hpN key base
  obtain ⟨layout, depth, safe⟩ := short_tree (List.finRange p) (C*V N+1) t
    (by simpa using count) (by simpa using ht) List.mem_finRange
  obtain ⟨b, sep, size, terms⟩ := root facts
  let eq := fun (u : Option (Fin N)) (x : Fin N) => decide (u = some x)
  obtain ⟨d, ⟨prog⟩⟩ := tree (f := eq) (h := height C N) b sep terms depth fit
    facts.height size (price_bound C N) (Nat.le_trans facts.width (larger C N))
    (fun i hi => Nat.le_trans (facts.budget i hi) (larger C N)) pos
  have time : work (singleCap C N) (height C N) 1 ≤ N^8 := by
    apply Nat.le_trans _ (Nat.le_self_pow (by decide : 8 ≠ 0) N)
    apply Nat.le_trans _ small
    unfold work
    apply Nat.le_trans (Nat.mul_le_mul_right _ pos)
    rw [← Nat.pow_succ', Nat.add_assoc]
    exact Nat.pow_le_pow_right above (by omega)
  have limit (i : Fin p) : layout.load i * Price (V N) (start N) (height C N) ≤
      singleBits C N := by
    rw [singleBits, Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_trans (Direct.leaves depth i) (load fit)) (price_bound C N)
  let q := atAddress d.compile (prog.weaken (l' := fun _ => singleBits C N) limit time time)
  refine online (d.compile.pull address) q ⟨q.coin.uniform, ?_, ?_,
    fun i => ⟨q.key i, q.size i, q.sep i⟩⟩ (Nat.pow_pos (by omega))
  · intro u r x
    have owners := Direct.owners (List.finRange p) (List.nodup_finRange _) List.mem_finRange
    exact (d.correct _ (owners layout) (address u) r x).trans (address_correct u x)
  · intro B hb u v
    exact d.private_tree B (safe B hb) (address u) (address v)

end DPF.Time
