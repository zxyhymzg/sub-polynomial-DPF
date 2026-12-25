import DPF.Placement
import DPF.Asymptotic

/-!
Explicit selection of the initial bit width, the radii and the tower index.
The field-existence statement concerns only the dyadic sampler fields.
-/
namespace DPF.Parameters
open Size (U V listLen)

/-- Only iterated quadratic extensions are required by the sampler. -/
def Fields : Prop := ∀ i : Nat, ∃ (K : Type) (f : Lean.Grind.Field K)
    (A : @Bias.FieldData K f), A.all.length = 2^(2^i)

theorem least (P : Nat → Prop) (he : ∃ n, P n) :
    ∃ b, P b ∧ ∀ n, P n → b ≤ n := by
  classical
  obtain ⟨n,hn⟩ := he
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hx : ∃ k, k < n ∧ P k
    · obtain ⟨k,hk,hp⟩ := hx
      exact ih k hk hp
    · exact ⟨n,hn,fun k hk => Nat.le_of_not_gt (fun h => hx ⟨k,h,hk⟩)⟩

theorem tower (s n : Nat) (hs : 2 ≤ s) :
    ∃ e m, 1 ≤ e ∧ m+1 = (s-1)*s^e ∧ n ≤ m ∧ (m ≤ s*s ∨ m ≤ s*(n+1)) := by
  let P := fun e : Nat => 1 ≤ e ∧ n < (s-1)*s^e
  have ex : ∃ e, P e := by
    refine ⟨n+1,by omega,?_⟩
    calc
      n < 2^(n+1) := Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
      _ ≤ s^(n+1) := Nat.pow_le_pow_left hs _
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (s^(n+1)) (show 1 ≤ s-1 by omega)
  obtain ⟨e,⟨he,hsize⟩,hmin⟩ := least P ex
  refine ⟨e,(s-1)*s^e-1,he,by omega,by omega,?_⟩
  by_cases h : e = 1
  · subst e; left
    rw [Nat.pow_one]
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right _ (by omega))
  · right
    have hx : (s-1)*s^(e-1) ≤ n := by
      apply Nat.le_of_not_gt
      intro hh
      have := hmin (e-1) ⟨by omega,hh⟩
      omega
    apply Nat.le_trans (Nat.sub_le _ _)
    rw [show s^e = s^(e-1)*s from by rw [← Nat.pow_succ]; congr 1; omega]
    rw [← Nat.mul_assoc,Nat.mul_comm _ s]
    exact Nat.mul_le_mul_left _ (by omega)

def degreeIndex (b d : Nat) := (((b+1)*d).log2 + 1).log2 + 1
def pick (b d : Nat) := 2^degreeIndex b d

def bits (a d : Nat) : Nat → Nat
  | 0 => a
  | i+1 => bits a d i + pick (bits a d i) d * 4

def radius (a d i : Nat) := 2^pick (bits a d i) d

theorem exact_length (a d i : Nat) :
    listLen (2^a) (radius a d) i = 2^bits a d i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [listLen,ih,bits, Nat.pow_add, Nat.pow_mul 2 _ 4]
    rfl

theorem radius_upper {a d i b : Nat} (hd : 0 < d)
    (hle : listLen (2^a) (radius a d) i ≤ 2^b) :
    radius a d i ≤ ((b+1)*d*2)^2 := by
  rw [exact_length] at hle
  have hi := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:Nat))).mp hle
  have hp := Nat.mul_pos (Nat.succ_pos (bits a d i)) hd
  let k := ((bits a d i+1)*d).log2 + 1
  have hk : 2^k ≤ (b+1)*d*2 := by
    unfold k
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt hp))
      (Nat.mul_le_mul_right _ (by omega)))
  apply Nat.le_trans _ (Nat.pow_le_pow_left hk 2)
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  change 2^(k.log2 + 1) ≤ k*2
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.log2_self_le (by unfold k; omega))

private theorem expMono {x y : Nat} (h : x ≤ y) : (2:Nat)^x ≤ 2^y :=
  Nat.pow_le_pow_right (by decide) h

theorem scale_le {S : Nat} (base : 4 ≤ S) : S ≤ 2^(2^(2^V S)) := by
  have hs : S < 2^(S.log2+1) := Nat.lt_log2_self
  have hu : S.log2 < 2^(U S+1) := Nat.lt_log2_self
  have hv := (Size.scale base).2.2
  exact Nat.le_trans (Nat.le_of_lt hs)
    (expMono (Nat.le_trans hu (expMono (by omega))))

theorem initial {S C p : Nat} {γ : Rat} (hp : 0 < p) (base : 4 ≤ S)
    (gap : 1 ≤ (((U S+1)^C:Nat):Rat)*γ) (hg : 0 < γ)
    (gapSize : C*V S+2 ≤ 2^V S) :
    ∃ a : Nat, p ≤ 2^a ∧ 2^a ≤ p*2^(2^V S) ∧ 2*(p:Rat) ≤ γ*(2^a:Nat) := by
  let a := p.log2+(C*V S+2)
  have h₀ : p ≤ 2^(p.log2+1) := Nat.le_of_lt Nat.lt_log2_self
  have h₁ : (U S+1)^C ≤ 2^(C*V S) := by
    have hv := (Size.scale base).2.2
    rw [Nat.mul_comm C (V S), Nat.pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have h₂ : 2*p*(U S+1)^C ≤ 2^a := by
    calc
      _ ≤ 2*2^(p.log2+1)*2^(C*V S) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h₀) h₁
      _ = 2^a := by
        rw [Nat.mul_comm 2 (2^(p.log2+1)), ← Nat.pow_succ, ← Nat.pow_add]
        unfold a; congr 1; omega
  refine ⟨a,Nat.le_trans h₀ (expMono (by unfold a; omega)),?_,?_⟩
  · unfold a; rw [Nat.pow_add]
    exact Nat.mul_le_mul (Nat.log2_self_le (Nat.ne_of_gt hp)) (expMono gapSize)
  · have h₃ := Rat.natCast_le_natCast.mpr h₂
    rw [Rat.natCast_mul,Rat.natCast_mul] at h₃
    have h₄ := Rat.mul_le_mul_of_nonneg_left h₃ (Rat.le_of_lt hg)
    have h₅ := Rat.mul_le_mul_of_nonneg_left gap (Rat.natCast_nonneg (a := p))
    grind

private theorem reciprocal {d : Nat} (hd : 0 < d) :
    ∃ e : Rat, 0 < e ∧ e*d = 1 := by
  have hp := Rat.natCast_pos.mpr hd
  let e := (1:Rat)/d
  have he : e*d = 1 := Rat.div_mul_cancel (by grind)
  refine ⟨e,?_,he⟩
  by_cases h : e ≤ 0
  · have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp)
    grind
  · grind

private theorem bias_size {a d i n : Nat} {ε : Rat}
    (he : 0 < ε) (hi : ε*d = 1)
    (h : listLen (2^a) (radius a d) i = 2^n) :
    ((n-1:Nat):Rat) ≤ ε*(radius a d i:Rat) := by
  rw [exact_length] at h
  have hn : bits a d i = n := by
    apply Nat.le_antisymm
    · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq h)
    · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq h.symm)
  have hl : (n-1)*d ≤ radius a d i := by
    rw [radius,hn,pick]
    apply Nat.le_trans (Nat.mul_le_mul_right d (show n-1 ≤ n+1 by omega))
    apply Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt Nat.lt_log2_self)
  have hcast := Rat.natCast_le_natCast.mpr hl
  rw [Rat.natCast_mul] at hcast
  have h₁ := Rat.mul_le_mul_of_nonneg_left hcast (Rat.le_of_lt he)
  calc
    _ = ((n-1:Nat):Rat) * (ε*d) := by rw [hi]; grind
    _ = ε * (((n-1:Nat):Rat) * d) := by grind
    _ ≤ _ := h₁

theorem parameters {S C h p t s D : Nat} {γ x : Rat} (fields : Fields)
    (base : 4 ≤ S) (parties : p ≤ S) (hd : 0 < D) (deg : D ≤ 2^(2*2^V S))
    (hs : 64*D ≤ s) (hs' : s ≤ 128*D) (c : Asymptotic.Choice S C h p t D γ x)
    (height : h ≤ 2^V S) (gapSize : C*V S+2 ≤ 2^V S) :
    ∃ (e m : Nat) (L : Size.Layout (V S) h p m) (ε : Rat),
      1 ≤ e ∧ m+1=(s-1)*s^e ∧ L.D = D ∧ L.s = s ∧
      Placement.Inputs L ε ∧ 2*(p:Rat) ≤ γ*L.n₀ := by
  have hp : 0 < p := by have := c.pos; omega
  obtain ⟨a,ha,hb,over⟩ := initial hp base c.gap c.range.1 gapSize
  let d := 256*D*2^h
  have hd' : 0 < d := Nat.mul_pos (Nat.mul_pos (by decide) hd) (Nat.pow_pos (by decide))
  obtain ⟨ε,hε,he⟩ := reciprocal hd'
  obtain ⟨e,m,he',hm,hl,hmin⟩ :=
    tower s (listLen (2^a) (radius a d) h) (by omega)
  let L : Size.Layout (V S) h p m := {
    n₀ := 2^a
    R := radius a d
    D := D
    s := s
    ppos := hp
    hle := height
    parties := Nat.le_trans parties (scale_le base)
    enough := ha
    start := hb
    degree := deg
    radiusPos := fun _ _ => Nat.pow_pos (by decide)
    radius := by
      intro i _ b hn
      apply Nat.le_trans (radius_upper hd' hn)
      unfold d
      rw [show 512 = 256*2 by decide]
      exact Nat.le_of_eq (by congr 1; ac_rfl)
    fieldSize := hs'
    long := hl
    minimal := hmin
  }
  refine ⟨e,m,L,ε,he',hm,rfl,rfl,?_,over⟩
  refine ⟨⟨a,rfl⟩,fun i _ => ⟨pick (bits a d i) d,rfl⟩,?_,?_,hε,?_⟩
  · intro i _
    exact fields (degreeIndex (bits a d i) d)
  · intro i _ n hn
    exact bias_size (a := a) (i := i) hε he hn
  · unfold d at he
    rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_pow] at he
    change ε*(256*(D:Rat)*2^h) ≤ 1
    grind

end DPF.Parameters
