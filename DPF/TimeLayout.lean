import DPF.TimeScale
import DPF.OneHot

/-!
# Public layouts for the bounded-cost one-hot construction

We reuse the deterministic layout at the original degree bound D. The
one-hot product has only digits S factors and fits this bound. All trees
and all public root functions are chosen before the coalition is fixed.
-/
namespace DPF.Time
open Size

private theorem encode {S N h : Nat} (facts : Facts S h) (hn : N+1 ≤ S) :
    ∃ repr : Option (Fin N) → Fin (digits S) → Fin (letters S),
      ∀ u v, repr u = repr v → u = v := by
  have pos : 0 < letters S := Nat.pow_pos (by decide)
  have fits (u : Option (Fin N)) : DigitBounds.number u < (letters S)^(digits S) := by
    apply Nat.lt_trans _ facts.capacity
    cases u <;> simp only [DigitBounds.number] <;> omega
  refine ⟨fun u => DigitBounds.digits _ pos (digits S) (DigitBounds.number u),?_⟩
  intro u v e
  exact DigitBounds.number_inj _ _
    (DigitBounds.digits_inj _ pos _ _ _ (fits u) (fits v) e)

/-- Express the sampling bound directly as a limit on the marked roots.
    Keeping the index list abstract avoids casts in the layout type. -/
private theorem place {I : Type} {S h m p t : Nat} {γ x ε : Rat}
    (ids : List I) (unique : ids.Nodup) (len : ids.length = m)
    (facts : Facts S h) (lim : Size.Layout (V S) h (List.finRange p).length m)
    (c : Asymptotic.Choice S 1 h (List.finRange p).length t lim.D γ x)
    (src : Placement.Inputs lim ε) (over : 2*((List.finRange p).length:Rat) ≤ γ*lim.n₀)
    (pos : 0 < lim.D) :
    ∃ trees : I → DPF.Layout (Fin p),
      (∀ B, ((List.finRange p).filter B).length ≤ t →
        (ids.filter (fun i => (trees i).bad B)).length ≤ m/(4*lim.D)) ∧
      (∀ i, (trees i).fitsDepth h) ∧
      (∀ q, budget ids (fun i => (trees i).load q) ≤ cap S) := by
  subst m
  obtain ⟨trees,depth,load,hist⟩ := Placement.place (List.nodup_finRange p)
    List.mem_finRange unique src t
  refine ⟨trees,?_,depth,fun q => Nat.le_trans (load q)
    (Nat.le_trans lim.capacity_exp facts.load)⟩
  intro B hb
  obtain ⟨_,_,_,initial,steps,positive,small,freq,bad⟩ := hist B hb
  exact Asymptotic.bad_share lim c over initial
    (fun i hi => Classical.choice (steps i hi)) positive pos small freq bad

private theorem number_trees {S m : Nat} (base : 4 ≤ S)
    (room : m+1 ≤ 2^(RS.widthBits S)) : m ≤ S^4 := by
  apply Nat.le_trans (Nat.le_of_lt room)
  unfold RS.widthBits
  rw [Nat.pow_add, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Size.scale base).1 4

private theorem root_size {S h : Nat} (facts : Facts S h) (small : cap S ≤ S) :
    digits S * letters S * RS.widthBits S ≤ S := by
  have h₁ := facts.root
  have h₂ : 2^(2^(start S)) ≤ Price (V S) (start S) h :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  exact Nat.le_trans (Nat.le_of_lt h₁) (Nat.le_trans h₂ (Nat.le_trans facts.price small))

private theorem large_U (k : Nat) : ∃ S₀ : Nat, ∀ S, S₀ ≤ S → k ≤ U S :=
  ⟨2^(2^k),fun _ hs => DigitBounds.large hs⟩

/-- Fix one uniform scale cutoff, then construct the forest, its outer
    encoding and bounded-size root expressions for every allowed p and t. -/
theorem layout :
    ∃ S₀ : Nat, ∀ S, S₀ ≤ S → ∀ N p t : Nat, N+1 ≤ S → p ≤ S → 2*t < p →
      2*p ≤ (Size.U S+1)^1*(p-2*t) →
      ∃ (h m : Nat) (A R : Type) (as : List A) (rs : List R)
        (enc : Masks (Fin N × Bool) R (Fin m) A)
        (f : Fin m → Gate.Bits A → Fin N → Bool) (trees : Fin m → DPF.Layout (Fin p)),
        Facts S h ∧ h ≤ 7*Size.V S ∧ m ≤ S^4 ∧ (∀ i, i ∈ as) ∧ (∀ i, i ∈ rs) ∧
        as.length + 1 ≤ 2^(2^(start S)) ∧ rs.length ≤ S^5 ∧
        (∀ B, ((List.finRange p).filter B).length ≤ t →
          enc.Rank (fun i => (trees i).bad B)) ∧
        (∀ u w x, DPF.total (List.finRange m)
          (fun i => f i (enc.enc u w i) x) = point u x) ∧
        (∀ i x, Coordinates.Terms (as.map (fun i (y : Gate.Bits A) => y i))
          3 (level S) (cap S) (fun y => f i y x)) ∧
        (∀ i, (trees i).fitsDepth h) ∧
        (∀ q, budget (List.finRange m) (fun i => (trees i).load q) ≤ cap S) := by
  obtain ⟨s₀,stop⟩ := stopping 1
  obtain ⟨s₁,big⟩ := large_U (4*(500*4096+4))
  obtain ⟨s₂,ready⟩ := eventually
  obtain ⟨s₃,small⟩ := subpolynomial 0 1
  refine ⟨max (max 4 s₀) (max s₁ (max s₂ s₃)),?_⟩
  intro S hs N p t hn hp ht gap
  have base : 4 ≤ S := by omega
  have huge := big S (by omega)
  have hu : 12 ≤ U S := by omega
  have little : cap S ≤ S := by simpa using (small S (by omega))
  obtain ⟨pos,degree,lo,hi,_⟩ := DigitBounds.bounds hu
  let ps := List.finRange p
  have hlen : ps.length = p := List.length_finRange
  have hp' : ps.length ≤ S := by rw [hlen]; exact hp
  obtain ⟨h,γ,x,c,height,slack,_⟩ :=
    stop S (by omega) ps.length t (DigitBounds.D S)
      (by rw [hlen]; exact ht) pos degree (by rw [hlen]; exact gap)
  have hh : h ≤ 7*V S := c.depth base degree
  have facts := ready S (by omega) h hh
  obtain ⟨_,m,lim,ε,_,_,eqD,_,src,over⟩ :=
    Parameters.parameters Parameters.fields base hp' pos degree lo hi c height slack
  have hm : 0 < m := Nat.lt_of_lt_of_le (lim.nonempty h (Nat.le_refl _)) lim.long
  have room := RS.room base huge hp' lim
  have count := number_trees base room
  obtain ⟨trees,marked,depth,load⟩ := place (List.finRange m) (List.nodup_finRange m)
    List.length_finRange facts lim (by rw [eqD]; exact c) src over (by rw [eqD]; exact pos)
  obtain ⟨K,inst,⟨F⟩⟩ := BinaryField.exists_field (U S+2)
  obtain ⟨repr,inj⟩ := encode facts hn
  obtain ⟨A,R,as,rs,enc,f,fullA,fullR,lenA,lenR,rank,recover,terms⟩ :=
    oneHot F room hm facts.degree (Coordinates.pow_le_width (level S)) repr inj
  refine ⟨h,m,A,R,as,rs,enc,f,trees,facts,hh,count,fullA,fullR,
    Nat.le_trans (Nat.add_le_add_right lenA 1) facts.root,?_,?_,recover,
    fun i x => (terms i x).more facts.terms,depth,load⟩
  · apply Nat.le_trans lenR
    rw [show (5:Nat) = 4+1 from rfl,Nat.pow_succ S 4,Nat.mul_comm (S^4)]
    exact Nat.mul_le_mul (root_size facts little) count
  · intro B hb
    apply rank
    rw [← eqD]
    exact marked B hb

end DPF.Time
