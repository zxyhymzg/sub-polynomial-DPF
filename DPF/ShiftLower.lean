import DPF.ShiftBase

/-!
Degree reduction. The scalar t^i for the i-th position replaces a finite
field basis element. The interpolation argument only manipulates leading
coefficients and equality of Boolean functions. No infinite randomness or
infinite keys occur. This proof bounds degrees, not expansion size.
-/
namespace DPF.Shift

def delta (F : Fn) (z : Z) (y : Y) := F z (shift z y) ^^ F z y

/-- A bounded polynomial with the same difference as F. -/
def Realize (k d r : Nat) (F : Fn) := ∃ G, Bound k d r G ∧ ∀ z y, delta G z y = delta F z y

variable {k d r : Nat} {F G : Fn}

theorem Realize.refl (h : Bound k d r F) : Realize k d r F :=
  ⟨F,h,fun _ _ => rfl⟩

theorem Realize.mono (h : Realize k d r F) {k' r'} (hk : k ≤ k') (hr : r ≤ r') :
    Realize k' d r' F := by
  obtain ⟨G,hg,e⟩ := h
  exact ⟨G,hg.mono hk hr,e⟩

theorem Realize.xor (h : Realize k d r F) (hg : Realize k d r G) :
    Realize k d r (fun z y => F z y ^^ G z y) := by
  obtain ⟨A,ha,he⟩ := h
  obtain ⟨B,hb,hf⟩ := hg
  refine ⟨_,ha.xor hb,fun z y => ?_⟩
  have dist (a b c d : Bool) :
      ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
    simp only [Bool.xor_assoc]; rw [Bool.xor_left_comm b]
  unfold delta at *
  rw [dist,he,hf,dist]

def Low (A : List Nat) (k d : Nat) (f : C) :=
  Realize k d (A.length - 1) (fun z y => mon A z && f y)

theorem lowClosed (A : List Nat) : Closed (Low A k d) := by
  constructor
  · simp only [Low,zero,Bool.and_false]
    exact Realize.refl Bound.zero
  · intro f g hf hg
    unfold Low at *
    simp only [plus, Bool.and_xor_distrib_left]
    exact hf.xor hg

def mask : List Nat → Bits → Z → Bool
  | [], [], _ => true
  | i::is, b::bs, z => (z i ^^ !b) && mask is bs z
  | _, _, _ => false

theorem mask_true (A : List Nat) (bs : Bits) (z : Z) :
    mask A bs z = true ↔ A.map z = bs := by
  induction A generalizing bs with
  | nil => cases bs <;> simp [mask]
  | cons i is ih =>
    cases bs with
    | nil => simp [mask]
    | cons b bs =>
      have h : (z i ^^ !b) = true ↔ z i = b := by cases z i <;> cases b <;> decide
      rw [mask, Bool.and_eq_true,h,ih]
      simp

theorem mask_bound (A : List Nat) (bs : Bits) :
    Bound k 0 A.length (fun z _ => mask A bs z) := by
  induction A generalizing bs with
  | nil =>
    cases bs
    · exact Bound.one
    · exact Bound.zero
  | cons i is ih =>
    cases bs with
    | nil => exact Bound.zero
    | cons b bs =>
      have h : Bound k 0 1 (fun z _ => z i ^^ !b) := by
        apply Bound.xor (Bound.coord i)
        cases b
        · exact Bound.one
        · exact Bound.zero
      rw [List.length_cons, Nat.add_comm]
      exact h.and (ih bs)

theorem mask_low (A : List Nat) (bs : Bits) (hlen : bs.length = A.length) :
    Bound k 0 (A.length-1) (fun z _ => mon A z ^^ mask A bs z) := by
  induction A generalizing bs with
  | nil =>
    cases bs
    · exact Bound.zero
    · simp at hlen
  | cons i is ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      have h : Bound k 0 is.length (fun z _ => z i && (mon is z ^^ mask is bs z)) := by
        cases is with
        | nil =>
          obtain rfl : bs = [] := List.length_eq_zero_iff.mp hlen
          simpa [mon,mask] using (@Bound.zero k 0 0)
        | cons j js =>
          have t := (Bound.coord (k := k) i).and (ih bs hlen)
          exact t.mono (by omega) (by simp; omega)
      have hh : Bound k 0 is.length (fun z _ => (!b) && mask is bs z) := by
        cases b
        · simpa using mask_bound (k := k) is bs
        · simpa using (@Bound.zero k 0 is.length)
      have alg (a b c d : Bool) :
          ((a && b) ^^ ((a ^^ c) && d)) = ((a && (b ^^ d)) ^^ (c && d)) := by
        cases a <;> cases b <;> cases c <;> cases d <;> rfl
      simp only [mon,mask,alg,List.length_cons,Nat.add_sub_cancel]
      exact h.xor hh

theorem low_of_fixed (A : List Nat) (bs : Bits) (hlen : bs.length = A.length)
    (f : C) (hf : Hom k d f)
    (hfix : ∀ z y, A.map z = bs → f (shift z y) = f y) : Low A k d f := by
  have h := (mask_low (k:=k) A bs hlen).and hf
  simp only [Nat.zero_add, Nat.add_zero] at h
  refine ⟨_,h,fun z y => ?_⟩
  unfold delta
  cases hm : mask A bs z with
  | false => simp [hm]
  | true =>
    have e := hfix z y ((mask_true _ _ _).mp hm)
    simp [e]

-- Multiplication by Σ_i t^i Y_(U+i), and by a single variable.
def spread : List Nat → List Nat → S → S
  | [], _, _ => zz
  | i::is, U, s => add (scale (fun y => y (i::U)) s) (delay (spread is U s))

theorem scale_linear (f : C) : Linear (scale f) :=
  ⟨scale_add f,fun x s => (atBits_scale x f s).symm⟩

theorem spread_linear (A U : List Nat) : Linear (spread A U) := by
  induction A with
  | nil =>
    constructor <;> intros <;> simp [spread]
  | cons i is ih =>
    constructor
    · intro s t
      simp only [spread, scale_add, ih.ad,delay_add]
      exact add_switch _ _ _ _
    · intro x s
      simp only [spread, ih.comm,atBits_add,atBits_delay,atBits_scale]

def action (A U : List Nat) (bs : Bits) (s : S) :=
  affine (spread A U) (scale (fun y => y U)) bs s

theorem action_cons (i : Nat) (A U : List Nat) (b : Bool) (bs : Bits) (s : S) :
    action (i::A) U (b::bs) s =
    add (scale (fun y => y (i::U) ^^ (b && y U)) s) (delay (action A U bs s)) := by
  simp only [action,affine,spread,atBits]
  rw [add_switch,delay_add]
  congr 1
  funext n y
  simp only [scale,add,plus,times,lin]
  cases b <;> simp [zz,zero,scale,times]
  cases y (i::U) <;> cases y U <;> simp

theorem action_hom (A U : List Nat) (bs : Bits) (s : S) (hu : U.length ≤ k)
    (hlen : bs.length = A.length) (hs : ∀ n, Hom (k+1) d (s n)) :
    ∀ n, Hom (k+1) (1+d) (action A U bs s n) := by
  induction A generalizing bs with
  | nil =>
    obtain rfl : bs = [] := List.length_eq_zero_iff.mp hlen
    intro n
    simp only [action,affine,spread,atBits,zz_add]
    exact Hom.closed.zero
  | cons i is ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      intro n
      rw [action_cons]
      apply Hom.closed.add
      · apply Hom.and _ (hs n)
        apply Hom.closed.add (Hom.coord _ (by simp [hu]))
        cases b
        · exact Hom.closed.zero
        · simpa using Hom.coord U (k:=k+1) (by omega)
      · cases n with
        | zero => exact Hom.closed.zero
        | succ n => exact ih bs hlen n

theorem action_fixed (A U : List Nat) (z : Z) (y : Y) (s : S)
    (hs : ∀ n, s n (shift z y) = s n y) :
    ∀ n, action A U (A.map z) s n (shift z y) = action A U (A.map z) s n y := by
  induction A with
  | nil => intro n; rfl
  | cons i is ih =>
    intro n
    rw [List.map_cons,action_cons]
    have e : ((shift z y) (i::U) ^^ (z i && shift z y U)) = (y (i::U) ^^ (z i && y U)) := by
      simp [shift,mon,Bool.and_xor_distrib_left,Bool.xor_left_comm, Bool.xor_comm]
    simp only [add,plus,scale,times]
    rw [e,hs]
    cases n with
    | zero => rfl
    | succ n => simp only [delay,ih]

def embed (f : C) : S
  | 0 => f
  | _+1 => zero

theorem scale_embed (f g : C) : scale f (embed g) = embed (times f g) := by
  funext n y
  cases n <;> simp [scale,embed,times,zero]

def liftSeries (A : List Nat) : List (List Nat) → Bits → S
  | [], _ => embed (fun _ => true)
  | U::Us, bs => action A U bs (liftSeries A Us bs)

theorem lift_poly (A : List Nat) (Us : List (List Nat)) :
    Poly Us.length (liftSeries A Us) (embed (prodY Us)) := by
  induction Us with
  | nil => exact fun _ => rfl
  | cons U Us ih =>
    have h := poly_extend ih (spread_linear A U) (scale_linear (fun y => y U))
    rw [scale_embed] at h
    exact h

theorem lift_hom (A : List Nat) (Us : List (List Nat)) (bs : Bits)
    (hu : ∀ U ∈ Us, U.length ≤ k) (hlen : bs.length = A.length) :
    ∀ n, Hom (k+1) Us.length (liftSeries A Us bs n) := by
  induction Us with
  | nil =>
    intro n
    cases n with
    | zero => exact Bound.one
    | succ n => exact Hom.closed.zero
  | cons U Us ih =>
    rw [List.length_cons,Nat.add_comm Us.length]
    exact action_hom A U bs _ (hu U (by simp)) hlen (ih (fun u h => hu u (List.mem_cons_of_mem U h)))

theorem lift_fixed (A : List Nat) (Us : List (List Nat)) (z : Z) (y : Y) :
    ∀ n, liftSeries A Us (A.map z) n (shift z y) = liftSeries A Us (A.map z) n y := by
  induction Us with
  | nil => intro n; cases n <;> rfl
  | cons U Us ih => exact action_fixed A U z y _ ih

/-- Core degree reduction for a monomial. Each step increases the maximum
coordinate length by one while preserving the number of y factors. -/
theorem lower_term (A : List Nat) (Us : List (List Nat))
    (hu : ∀ U ∈ Us, U.length ≤ k) (hd : Us.length < 2^A.length) :
    Low A (k+1) Us.length (prodY Us) := by
  have h : ∀ bs ∈ allBits A.length, ∀ i, Low A (k+1) Us.length (liftSeries A Us bs i) := by
    intro bs hbs i
    have hl := allBits_shape _ bs hbs
    apply low_of_fixed A bs hl _ (lift_hom A Us bs hu hl i)
    intro z y heq
    subst bs
    exact lift_fixed _ _ _ _ _
  exact interpolate (lowClosed A) (allBits A.length) A.length (allBits_nodup _)
    (allBits_shape _) (by rwa [allBits_length]) (lift_poly A Us) h 0

theorem lower_expr {p : Expr} (hp : Valid k d (r+1) p) (hd : d < 2^(r+1)) :
    Realize (k+1) d r (eval p) := by
  induction p with
  | nil => exact Realize.refl Bound.zero
  | cons t ts ih =>
    have ht := hp t (by simp)
    have hts := ih (fun i hi => hp i (List.mem_cons_of_mem t hi))
    apply Realize.xor (G:=eval ts) (F:=fun z y => mon t.1 z && prodY t.2 y) _ hts
    obtain ⟨h₁,h₂,h₃⟩ := ht
    by_cases he : t.1.length = r+1
    · have h := lower_term t.1 t.2 h₃ (by rwa [h₂,he])
      unfold Low at h
      rw [he,Nat.add_sub_cancel,h₂] at h
      exact h
    · exact Realize.refl (Bound.term t ⟨by omega, h₂, fun u hu => Nat.le_succ_of_le (h₃ u hu)⟩)

theorem lower (h : Bound k d (r+1) F) (hd : d < 2^(r+1)) :
    Realize (k+1) d r F := by
  obtain ⟨p,hp,he⟩ := h
  rw [← show eval p = F by funext z y; exact he z y]
  exact lower_expr hp hd

theorem reduce (s : Nat) (h : Bound k (2^r) (r+s) F) :
    Realize (k+s) (2^r) r F := by
  induction s generalizing k F with
  | zero => exact Realize.refl h
  | succ s ih =>
    obtain ⟨G,hg,he⟩ := lower (r:=r+s) h (Nat.pow_lt_pow_right (by decide) (by omega))
    obtain ⟨H,hh,hf⟩ := ih hg
    rw [show k+s.succ=k+1+s by omega]
    exact ⟨_,hh,fun z y => (hf z y).trans (he z y)⟩

end DPF.Shift
