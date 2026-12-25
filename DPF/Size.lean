import Std

/-!
Quantitative part of the honest-majority DPF proof. We work with integer
certificates instead of rounding real logarithms. Write v = ceil(log₂(J+1))
and take U = floor(log₂ log₂ S). All inequalities expose their constants.

The key input to these bounds is a length certificate: each child has at most
three pairs, each consisting of the second query and the tensor of the two
reconstruction vectors. There is no assumption on the final key size.
-/

namespace DPF.Size

/-- Number of multilinear monomials of degree at most d on b bits.
The two summands distinguish presence or absence of the last bit. -/
def width : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | b + 1, d + 1 => width b d + width b (d+1)

theorem width_le (b d : Nat) : width b d ≤ (b+1)^d := by
  induction b generalizing d with
  | zero => simp [width]
  | succ b ih =>
    cases d with
    | zero => simp [width]
    | succ d =>
      calc
        width (b+1) (d+1) = width b d + width b (d+1) := rfl
        _ ≤ (b+1)^d + (b+1)^(d+1) := Nat.add_le_add (ih d) (ih (d+1))
        _ = (b+1)^d * (b+1+1) := by
          rw [Nat.pow_succ, Nat.add_comm]
          exact (Nat.mul_succ _ _).symm
        _ ≤ (b+1+1)^d * (b+1+1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        _ = _ := (Nat.pow_succ _ _).symm

def k (j : Nat) := 1 + j * (j-1) / 2
/-- Allow ordered products with repetition. A position selects one of b
bits or the constant 1. The same bound works for the smaller multilinear
encoding by `width_le`. -/
def query (j b : Nat) := (b+1)^(3 * k j)
def coeff (j b : Nat) := (b+1)^(3 * j)

/-- Worst length of one child. A role sees at most three pairs. -/
def step (j b : Nat) :=
  3 * (query (j-1) (query j b) + coeff j b * coeff (j-1) (query j b))

/-- Bit-length bound written using a double logarithm witness. -/
def Bound (b e : Nat) : Prop := b + 1 ≤ 2 ^ (2 ^ e)

private theorem expMono {x y : Nat} (h : x ≤ y) : (2:Nat)^x ≤ 2^y :=
  Nat.pow_le_pow_right (by decide) h

theorem Bound.mono {b c e f : Nat} (he : Bound b e) (hc : c ≤ b) (hf : e ≤ f) :
    Bound c f :=
  Nat.le_trans (Nat.add_le_add_right hc 1) (Nat.le_trans he (expMono (expMono hf)))

private theorem k_le (j : Nat) : k j ≤ (j + 1) ^ 2 := by
  have hj : j * (j-1) ≤ j*j := Nat.mul_le_mul_left _ (by omega)
  unfold k
  rw [Nat.pow_succ, Nat.pow_one, Nat.mul_succ, Nat.succ_mul]
  omega

private theorem factor_le {j v : Nat} (hv : j+1 ≤ 2^v) :
    3 * k j + 1 ≤ 2^(2*v+2) ∧ 3*j + 1 ≤ 2^(2*v+2) := by
  have hsq : (j+1)^2 ≤ 2^(2*v) := by
    rw [Nat.mul_comm 2 v, Nat.pow_mul]
    exact Nat.pow_le_pow_left hv _
  have hj : j+1 ≤ (j+1)^2 := by
    rw [Nat.pow_succ, Nat.pow_one, Nat.mul_succ]
    omega
  have hK := k_le j
  rw [Nat.pow_add, Nat.pow_two]
  omega

private theorem width_bound {b e d u : Nat}
    (hb : Bound b e) (hd : d+1 ≤ 2^u) : Bound ((b+1)^d) (e+u) := by
  have hn : 1 ≤ (2:Nat)^e := Nat.pow_pos (by decide)
  have hp : 1 ≤ (2:Nat)^(2^e*d) := Nat.pow_pos (by decide)
  unfold Bound
  rw [Nat.pow_add]
  calc
    (b+1)^d + 1 ≤ (2^(2^e))^d + 1 :=
      Nat.add_le_add_right (Nat.pow_le_pow_left hb _) 1
    _ = 2^(2^e*d) + 1 := by rw [Nat.pow_mul]
    _ ≤ 2^(2^e*d+1) := by rw [Nat.pow_succ]; omega
    _ ≤ 2^(2^e*2^u) := by
      apply expMono
      have hx := Nat.mul_le_mul_left (2^e) hd
      rw [Nat.mul_succ] at hx
      omega

theorem round_bound {j b v e : Nat} (hb : Bound b e) (hv : j+1 ≤ 2^v) :
    Bound (query j b) (e+(2*v+2)) ∧ Bound (coeff j b) (e+(2*v+2)) :=
  ⟨width_bound hb (factor_le hv).1, width_bound hb (factor_le hv).2⟩

private theorem combine_bound {a b c e : Nat}
    (ha : Bound a e) (hb : Bound b e) (hc : Bound c e) :
    Bound (3 * (a + b*c)) (e+3) := by
  let m : Nat := 2^e
  let p : Nat := 2^m
  have hm : 1 ≤ m := Nat.pow_pos (by decide)
  have hp : 1 ≤ p := Nat.pow_pos (by decide)
  have hap : a+1 ≤ p := ha
  have hbc : b*c ≤ p*p :=
    Nat.mul_le_mul (Nat.le_trans (Nat.le_succ _) hb) (Nat.le_trans (Nat.le_succ _) hc)
  have hpp : p ≤ p*p := by simpa using Nat.mul_le_mul_left p hp
  unfold Bound
  calc
    3*(a+b*c)+1 ≤ p*p*8 := by omega
    _ = 2^(m + m + 3) := by rw [Nat.pow_add, Nat.pow_add]
    _ ≤ 2^(2^(e+3)) := by
      apply expMono
      rw [Nat.pow_add]
      change m + m + 3 ≤ m*8
      omega

/-- One ternary split raises the double logarithm by at most 4v+7.
The leading 4 comes from the two degree bounds of order j². -/
theorem step_bound {j b v e : Nat} (hb : Bound b e) (hv : j+1 ≤ 2^v) :
    Bound (step j b) (e+(4*v+7)) := by
  obtain ⟨hq, hc⟩ := round_bound hb hv
  obtain ⟨hq', hc'⟩ := round_bound (j := j-1) hq (v := v) (by omega)
  have hs := combine_bound hq' (hc.mono (Nat.le_refl _) (by omega)) hc'
  exact hs.mono (Nat.le_refl _) (by omega)

/-- Every bit-length path satisfying the two-round gate budget is covered.
A path may use a different role (hence a different length) at every node. -/
structure Path (J h : Nat) (b : Nat → Nat) : Prop where
  root : b 0 + 1 ≤ 2^(J+1)
  child : ∀ i, i < h → b (i+1) ≤ step (J-2*i) (b i)

theorem path_bound {J h v : Nat} {b : Nat → Nat}
    (path : Path J h b) (hv : J+1 ≤ 2^v) :
    Bound (b h) (v + h*(4*v+7)) := by
  have aux : ∀ i, i ≤ h → Bound (b i) (v + i*(4*v+7)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Nat.zero_mul, Nat.add_zero]
      exact Nat.le_trans path.root (expMono hv)
    | succ i ih =>
      intro hi
      have hb := ih (by omega)
      have ht := step_bound (j := J-2*i) (v := v) hb (by omega)
      rw [Nat.succ_mul]
      exact ht.mono (path.child i hi) (by omega)
  exact aux h (Nat.le_refl _)

/-! ## The tree list and per-party load -/

def ceilRatio (a b : Nat) := (a+b-1) / b

theorem ceil_charge {a b : Nat} (h : b ≤ a) : ceilRatio a b * b ≤ 2*a := by
  unfold ceilRatio
  exact Nat.le_trans (Nat.div_mul_le_self _ _) (by omega)

/-- At stage i each old tree gives three ordered copies for each of R(i)^4
pairs of translations. Its index map in each of the three roles is a
permutation. This is the *count* recurrence, before repeating the list. -/
def listLen (n₀ : Nat) (R : Nat → Nat) : Nat → Nat
  | 0 => n₀
  | i+1 => listLen n₀ R i * R i ^ 4

def occurrences (n₀ p : Nat) (R : Nat → Nat) : Nat → Nat
  | 0 => ceilRatio n₀ p
  | i+1 => occurrences n₀ p R i * 3 * R i ^ 4

def capacity (n₀ p m : Nat) (R : Nat → Nat) (h : Nat) :=
  occurrences n₀ p R h * ceilRatio m (listLen n₀ R h)

theorem occurrences_bound {n₀ p : Nat} (R : Nat → Nat) (h : Nat) (hs : p ≤ n₀) :
    occurrences n₀ p R h * p ≤ 2 * 3^h * listLen n₀ R h := by
  induction h with
  | zero => simpa [occurrences, listLen] using ceil_charge hs
  | succ i ih =>
    rw [occurrences, listLen, Nat.pow_succ 3 i]
    calc
      _ = occurrences n₀ p R i * p * (3 * R i ^ 4) := by ac_rfl
      _ ≤ 2 * 3^i * listLen n₀ R i * (3 * R i ^ 4) := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

theorem capacity_bound {n₀ p m h : Nat} {R : Nat → Nat}
    (hs : p ≤ n₀) (hn : 0 < listLen n₀ R h) (hm : listLen n₀ R h ≤ m) :
    capacity n₀ p m R h * p ≤ 4 * 3^h * m := by
  let n := listLen n₀ R h
  apply Nat.le_of_mul_le_mul_right _ hn
  unfold capacity
  calc
    _ = (occurrences n₀ p R h * p) * (ceilRatio m n * n) := by unfold n; ac_rfl
    _ ≤ (2 * 3^h * n) * (2*m) := Nat.mul_le_mul (occurrences_bound R h hs) (ceil_charge hm)
    _ = _ := by rw [show (4:Nat) = 2*2 from rfl]; unfold n; ac_rfl

/-- Explicit elementary constraints on the input dimensions of the sampler.
The last condition holds both for e=1 and when e>1 is the first tower level
with at least n_h slots. No condition on the final bit count is needed. -/
structure Layout (v h p m : Nat) where
  n₀ : Nat
  R : Nat → Nat
  D : Nat
  s : Nat
  ppos : 0 < p
  hle : h ≤ 2^v
  parties : p ≤ 2^(2^(2^v))
  enough : p ≤ n₀
  start : n₀ ≤ p * 2^(2^v)
  degree : D ≤ 2^(2*2^v)
  radiusPos : ∀ i, i < h → 0 < R i
  radius : ∀ i, i < h → ∀ b, listLen n₀ R i ≤ 2^b →
    R i ≤ ((b+1) * 512 * D * 2^h)^2
  fieldSize : s ≤ 128 * D
  long : listLen n₀ R h ≤ m
  minimal : m ≤ s*s ∨ m ≤ s * (listLen n₀ R h + 1)

namespace Layout
variable {v h p m : Nat}

theorem nonempty (L : Layout v h p m) :
    ∀ i, i ≤ h → 0 < listLen L.n₀ L.R i := by
  intro i
  induction i with
  | zero => exact fun _ => Nat.lt_of_lt_of_le L.ppos L.enough
  | succ i ih =>
    intro hi
    rw [listLen]
    exact Nat.mul_pos (ih (by omega)) (Nat.pow_pos (L.radiusPos i hi))

private theorem bits_budget {T i : Nat} (hi : i ≤ T) :
    2^T + (T + i*(128*T)) + 1 ≤ 2^(2*T+8) := by
  have hT : T < 2^T := Nat.lt_two_pow_self
  have hh : i*(128*T) ≤ 128*(2^T*2^T) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have hm : 2^T ≤ 2^T*2^T := by
    simpa using Nat.mul_le_mul_left (2^T) (show 1 ≤ 2^T by omega)
  rw [Nat.pow_add, Nat.two_mul, Nat.pow_add]
  omega

private theorem radius_bound (L : Layout v h p m) {i : Nat}
    (hi : i < h) (hn : listLen L.n₀ L.R i ≤ p * 2^(2^v + i*(128*2^v))) :
    L.R i ≤ 2^(32*2^v) := by
  let T : Nat := 2^v
  have hp : 1 ≤ T := Nat.pow_pos (by decide)
  have hh : h ≤ T := L.hle
  have hm : listLen L.n₀ L.R i ≤ 2^(2^T + (T + i*(128*T))) := by
    rw [Nat.pow_add]
    exact Nat.le_trans hn (Nat.mul_le_mul_right _ L.parties)
  -- Rounding the extension degree up to a power of two can square the radius.
  have budget : 2^T + (T + i*(128*T)) + 1 ≤ 2^(13*T-9) := by
    by_cases h₁ : T = 1
    · have h₀ : i = 0 := by omega
      rw [h₀,h₁]
      decide
    · exact Nat.le_trans (bits_budget (show i ≤ T by omega)) (expMono (by omega))
  calc
    _ ≤ _ := L.radius i hi _ hm
    _ ≤ (2^(13*T-9) * 2^9 * 2^(2*T) * 2^h)^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ budget) L.degree)) _
    _ = 2^((13*T-9+9+2*T+h)*2) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_mul]
    _ ≤ 2^(32*T) := expMono (by omega)

/-- A bootstrap: the radius depends on the current list length, so the
bound for each prefix is used to bound the growth in the next round. -/
theorem length_bound (L : Layout v h p m) :
    ∀ i, i ≤ h → listLen L.n₀ L.R i ≤ p * 2^(2^v + i*(128*2^v)) := by
  intro i
  induction i with
  | zero => simpa [listLen] using fun _ : 0 ≤ h => L.start
  | succ i ih =>
    intro hi
    have hn := ih (by omega)
    have hr := L.radius_bound hi hn
    let T : Nat := 2^v
    rw [listLen]
    calc
      _ ≤ p * 2^(T + i*(128*T)) * (2^(32*T))^4 :=
        Nat.mul_le_mul hn (Nat.pow_le_pow_left hr _)
      _ = p * 2^(T + i*(128*T) + (32*T)*4) := by
        rw [Nat.pow_add 2 (T+i*(128*T)) ((32*T)*4), Nat.pow_mul 2 (32*T) 4, Nat.mul_assoc]
      _ = _ := by
        rw [Nat.succ_mul i (128 * 2^v)]
        have hq : T + i*(128*T) + 32*T*4 = 2^v + (i*(128*2^v) + 128*2^v) := by
          unfold T; omega
        rw [hq]

theorem tower_bound (L : Layout v h p m) :
    m ≤ listLen L.n₀ L.R h * 2^(32*2^v) := by
  let T : Nat := 2^v
  let n := listLen L.n₀ L.R h
  have hn : 1 ≤ n := L.nonempty h (Nat.le_refl _)
  have ht : 1 ≤ T := Nat.pow_pos (by decide)
  have hs : L.s ≤ 2^(16*T) := by
    calc
      _ ≤ 2^7 * 2^(2*T) := Nat.le_trans L.fieldSize (Nat.mul_le_mul_left _ L.degree)
      _ = 2^(7+2*T) := (Nat.pow_add _ _ _).symm
      _ ≤ _ := expMono (by omega)
  have hq : 2^(16*T) * 2^(16*T) = 2^(32*T) := by
    rw [← Nat.pow_add]; congr 1; omega
  change m ≤ n * 2^(32*T)
  rw [← hq]
  rcases L.minimal with h₁ | h₂
  · have hx := Nat.le_trans h₁ (Nat.mul_le_mul hs hs)
    exact Nat.le_trans hx (by simpa using Nat.mul_le_mul_right (2^(16*T) * 2^(16*T)) hn)
  · have ht' : 2 ≤ 2^(16*T) := expMono (x := 1) (by omega)
    calc
      _ ≤ L.s * (n+1) := h₂
      _ ≤ 2^(16*T) * (n*2) := Nat.mul_le_mul hs (by omega)
      _ ≤ 2^(16*T) * (n*2^(16*T)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht')
      _ = _ := by ac_rfl

/-- Upper bound on all leaf positions of a single participant, not the sum
over participants. In particular there is no extraneous factor p. -/
theorem capacity_exp (L : Layout v h p m) :
    capacity L.n₀ p m L.R h ≤ 2^(2^(2*v+9)) := by
  let T : Nat := 2^v
  have ht : 1 ≤ T := Nat.pow_pos (by decide)
  have hh : h ≤ T := L.hle
  have hT : T ≤ T*T := by simpa using Nat.mul_le_mul_left T ht
  have hM : h*(128*T) ≤ 128*(T*T) := by
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh)
  have hx : 2^(2*v+9) = T*T*512 := by
    rw [Nat.pow_add, Nat.two_mul, Nat.pow_add]
  have ha : 3^h ≤ 2^(2*h) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hb : m ≤ p * 2^(T + h*(128*T)) * 2^(32*T) :=
    Nat.le_trans L.tower_bound (Nat.mul_le_mul_right _ (L.length_bound h (Nat.le_refl _)))
  apply Nat.le_of_mul_le_mul_right _ L.ppos
  calc
    _ ≤ 4 * 3^h * m := capacity_bound L.enough (L.nonempty h (Nat.le_refl _)) L.long
    _ ≤ 2^2 * 2^(2*h) * (p * 2^(T + h*(128*T)) * 2^(32*T)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
    _ = (2^2 * 2^(2*h) * 2^(T + h*(128*T)) * 2^(32*T)) * p := by ac_rfl
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, hx]
      apply expMono
      omega

end Layout

/-- The number of bits actually stored, summing over the participant's
assigned leaves, in their public order. No padding between leaves. -/
def keyBits (h : Nat) (a : List (Nat → Nat)) := (a.map (fun b => b h)).sum

theorem keyBits_le {h J v : Nat} {a : List (Nat → Nat)}
    (hv : J+1 ≤ 2^v) (paths : ∀ b ∈ a, Path J h b) :
    keyBits h a ≤ a.length * 2^(2^(v + h*(4*v+7))) := by
  induction a with
  | nil => simp [keyBits]
  | cons b a ih =>
    have hb := path_bound (paths b (by simp)) hv
    have ha := ih (by intro c hc; exact paths c (List.mem_cons_of_mem _ hc))
    rw [keyBits, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul a.length]
    rw [Nat.add_comm (b h)]
    exact Nat.add_le_add ha (Nat.le_trans (Nat.le_succ _) hb)

/-- The combined numerical certificate. The list records leaf paths held by
one participant. Its length is checked against the exact recurrence for the
sampler, independently of the maximum individual path length. -/
structure Key (v h J p m : Nat) where
  layout : Layout v h p m
  paths : List (Nat → Nat)
  fits : J+1 ≤ 2^v
  nodes : ∀ b ∈ paths, Path J h b
  load : paths.length ≤ capacity layout.n₀ p m layout.R h

namespace Key
variable {v h J p m : Nat}

def bits (A : Key v h J p m) := keyBits h A.paths

theorem bound (A : Key v h J p m) :
    A.bits ≤ 2^(2^(2*v + 10 + h*(4*v+7))) := by
  let E := 2*v + 9 + h*(4*v+7)
  have hl : A.paths.length ≤ 2^(2^E) :=
    Nat.le_trans A.load (Nat.le_trans A.layout.capacity_exp
      (expMono (expMono (by unfold E; omega))))
  have he : 2^(2^(v + h*(4*v+7))) ≤ 2^(2^E) :=
    expMono (expMono (by unfold E; omega))
  calc
    _ ≤ _ := keyBits_le A.fits A.nodes
    _ ≤ 2^(2^E) * 2^(2^E) := Nat.mul_le_mul hl he
    _ = 2^(2^(E+1)) := by rw [← Nat.pow_add, Nat.pow_succ 2 E, Nat.mul_two]
    _ ≤ _ := expMono (expMono (by unfold E; omega))

/-- If h ≤ C v, the double logarithm is at most (12+11C)v².
This is the key-size exponent in Theorem 1. -/
theorem quadratic (A : Key v h J p m) {C : Nat}
    (hv : 1 ≤ v) (hh : h ≤ C*v) :
    A.bits ≤ 2^(2^((12+11*C)*(v*v))) := by
  have hsq : v ≤ v*v := by simpa using Nat.mul_le_mul_left v hv
  have hm : h*(4*v+7) ≤ (11*C)*(v*v) := by
    calc
      _ ≤ C*v * (11*v) := Nat.mul_le_mul hh (by omega)
      _ = _ := by ac_rfl
  apply Nat.le_trans A.bound
  apply expMono
  apply expMono
  rw [Nat.add_mul 12 (11*C)]
  omega

/-- The factor n expresses a desired exponent 1/n in the key length.
This finite version also makes the threshold trade-off explicit. -/
theorem root_bound (A : Key v h J p m) {U S n : Nat}
    (hs : 2^(2^U) ≤ S) (he : 2*v + 10 + h*(4*v+7) + n ≤ U) :
    A.bits ^ n ≤ S := by
  let E := 2*v + 10 + h*(4*v+7)
  have hn : n ≤ 2^n := Nat.le_of_lt Nat.lt_two_pow_self
  calc
    _ ≤ (2^(2^E))^n := Nat.pow_le_pow_left A.bound _
    _ = 2^(2^E*n) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2^(2^E * 2^n) := expMono (Nat.mul_le_mul_left _ hn)
    _ = 2^(2^(E+n)) := by rw [Nat.pow_add 2 E n]
    _ ≤ 2^(2^U) := expMono (expMono he)
    _ ≤ _ := hs
end Key

/-! ## Integer form of the asymptotic claims

Subpolynomial means: for each fixed natural n, eventually the n-th power
of the bit count is at most S. The logarithms below are actual floor logs,
not free variables that could be made large independently of S.
-/

def U (S : Nat) := S.log2.log2
def V (S : Nat) := (U S).log2 + 2

theorem scale {S : Nat} (hs : 4 ≤ S) :
    2^(2^(U S)) ≤ S ∧ 2^(V S) ≤ 4*U S ∧ 2*U S < 2^(V S) := by
  have hS : S ≠ 0 := by omega
  have ha : 2 ≤ S.log2 := (Nat.le_log2 hS).2 hs
  have hu : 2^(U S) ≤ S.log2 := Nat.log2_self_le (by omega)
  have hU : 1 ≤ U S := (Nat.le_log2 (show S.log2 ≠ 0 by omega)).2 ha
  constructor
  · exact Nat.le_trans (expMono hu) (Nat.log2_self_le hS)
  · have hq : U S < 2^((U S).log2+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at hq
    unfold V
    rw [Nat.pow_add]
    have hk := Nat.log2_self_le (show U S ≠ 0 by omega)
    omega

private theorem eventual_scale (q : Nat) :
    ∃ S₀ : Nat, ∀ S, S₀ ≤ S → 4 ≤ S ∧ q ≤ V S := by
  refine ⟨max 4 (2^(2^(2^q))), ?_⟩
  intro S hs
  have hS : 4 ≤ S := Nat.le_trans (Nat.le_max_left _ _) hs
  have hbig : 2^(2^(2^q)) ≤ S := Nat.le_trans (Nat.le_max_right _ _) hs
  have hs' := (Nat.le_log2 (show S ≠ 0 by omega)).2 hbig
  have hq₁ : 0 < 2^q := Nat.pow_pos (by decide)
  have hq₂ : 0 < 2^(2^q) := Nat.pow_pos (by decide)
  have hu : 2^q ≤ U S := (Nat.le_log2 (show S.log2 ≠ 0 by omega)).2 hs'
  have hv := (Nat.le_log2 (show U S ≠ 0 by omega)).2 hu
  unfold V
  omega

/-- A completely discrete exponential-dominates-quadratic estimate. -/
private theorem eventually_quadratic {k n v : Nat} (hv : 3*(64*(k+n)+2) ≤ v) :
    4*(k*(v*v)+n) ≤ 2^v := by
  let w := v/3
  have hw : 64*(k+n)+2 ≤ w := by unfold w; omega
  have ht : 3*w ≤ v := by unfold w; omega
  have hz : v ≤ 4*w := by unfold w; omega
  have hp : 1 ≤ v*v := Nat.mul_pos (by omega) (by omega)
  have hn : n ≤ n*(v*v) := by simpa using Nat.mul_le_mul_left n hp
  have hx : w ≤ 2^w := Nat.le_of_lt Nat.lt_two_pow_self
  calc
    _ ≤ 4*((k+n)*(v*v)) := by rw [Nat.add_mul]; omega
    _ ≤ 4*((k+n)*(4*w*(4*w))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul hz hz))
    _ = (4*4*4)*(k+n)*(w*w) := by ac_rfl
    _ ≤ w*(w*w) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2^w*(2^w*2^w) := Nat.mul_le_mul hx (Nat.mul_le_mul hx hx)
    _ = 2^(3*w) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    _ ≤ _ := expMono ht

theorem envelope_subpoly (k n : Nat) :
    ∃ S₀ : Nat, ∀ S, S₀ ≤ S → (2^(2^(k*(V S*V S))))^n ≤ S := by
  obtain ⟨S₀, hg⟩ := eventual_scale (3*(64*(k+n)+2))
  refine ⟨S₀, ?_⟩
  intro S hS
  obtain ⟨hs, hv⟩ := hg S hS
  obtain ⟨h₁,h₂,_⟩ := scale hs
  have hq := eventually_quadratic (k := k) (n := n) hv
  have hn : n ≤ 2^n := Nat.le_of_lt Nat.lt_two_pow_self
  rw [← Nat.pow_mul]
  apply Nat.le_trans _ h₁
  apply expMono
  calc
    _ ≤ _ := Nat.mul_le_mul_left (2^(k*(V S*V S))) hn
    _ = 2^(k*(V S*V S)+n) := (Nat.pow_add _ _ _).symm
    _ ≤ _ := expMono (by omega)

/-- Main asymptotic consequence for h=O(log log log S). -/
theorem subpoly (C n : Nat) :
    ∃ S₀ : Nat, ∀ S, S₀ ≤ S → ∀ {h J p m : Nat}, h ≤ C * V S →
      ∀ A : Key (V S) h J p m, A.bits^n ≤ S := by
  obtain ⟨S₀, hg⟩ := envelope_subpoly (12+11*C) n
  refine ⟨S₀, ?_⟩
  intro S hs h J p m hh A
  exact Nat.le_trans (Nat.pow_le_pow_left (A.quadratic (by unfold V; omega) hh) _)
    (hg S hs)

/-- A finite slack calculation. The asymptotic leading coefficient 4 is
preserved; there is no loss to 11 from the simpler quadratic bound. -/
private theorem slack {r v h u n : Nat} (hr : 0 < r) (hv : 4*r ≤ v)
    (hh : 4*(r+1)*v*h ≤ r*u) (hn : 2*(r+1)*(2*v+10+n) ≤ u) :
    2*v+10+h*(4*v+7)+n ≤ u := by
  have h₇ : 14*(r+1)*h ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ hr
    calc
      _ = (14*r)*((r+1)*h) := by ac_rfl
      _ ≤ (4*v)*((r+1)*h) := Nat.mul_le_mul_right _ (by omega)
      _ = 4*(r+1)*v*h := by ac_rfl
      _ ≤ _ := hh
  have h₄ : 2*(r+1)*(h*(4*v+7)) ≤ 2*(r*u)+u := by
    calc
      _ = 2*(4*(r+1)*v*h) + (2*7)*(r+1)*h := by
        rw [Nat.mul_add h (4*v) 7, Nat.mul_add (2*(r+1))]
        congr 1 <;> ac_rfl
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ hh) h₇
  apply Nat.le_of_mul_le_mul_left (c := 2*(r+1)) _ (by omega)
  rw [show 2*v+10+h*(4*v+7)+n = (2*v+10+n)+h*(4*v+7) by omega]
  rw [Nat.mul_add (2*(r+1)) (2*v+10+n), Nat.mul_assoc 2 (r+1) u, Nat.succ_mul r u]
  omega

/-- Sharp depth regime: for any fixed threshold a < 1/4 written as
r/(4(r+1)), every h with h*V(S) ≤ a*U(S) gives subpolynomial keys.
The analytic deduction of h from gamma is separate. -/
theorem near_subpoly (r n : Nat) (hr : 0 < r) :
    ∃ S₀ : Nat, ∀ S, S₀ ≤ S → ∀ {h J p m : Nat},
      4*(r+1)*V S*h ≤ r * U S →
      ∀ A : Key (V S) h J p m, A.bits^n ≤ S := by
  let k := 2*(r+1)*12
  let q := 2*(r+1)*n
  obtain ⟨S₀, hg⟩ := eventual_scale (4*r + 3*(64*(k+q)+2))
  refine ⟨S₀, ?_⟩
  intro S hS h J p m hh A
  obtain ⟨hs, hv⟩ := hg S hS
  obtain ⟨hu, ht, _⟩ := scale hs
  have hq := eventually_quadratic (v := V S) (k := k) (n := q) (by omega)
  have hsquare : V S ≤ V S * V S :=
    by simpa using Nat.mul_le_mul_left (V S) (show 1 ≤ V S by omega)
  have hc : 2*(r+1)*(2*V S+10+n) ≤ U S := by
    calc
      _ ≤ 2*(r+1)*(12*(V S * V S)+n) := Nat.mul_le_mul_left _ (by omega)
      _ = k*(V S * V S)+q := by
        rw [Nat.mul_add (2*(r+1)) (12*(V S * V S)), ← Nat.mul_assoc (2*(r+1)) 12]
      _ ≤ U S := by omega
  exact A.root_bound hu (slack hr (by omega) hh hc)

end DPF.Size
