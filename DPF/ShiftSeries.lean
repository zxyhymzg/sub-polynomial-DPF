import Std

/-!
A division-free interpolation lemma for the degree reduction. A list of bits b
represents the scalar polynomial b₀ + b₁t + ···. The module consists of formal
power series with coefficients in a space of Boolean functions. We never divide
by a scalar in this module. Cancellation follows from its lowest nonzero bit.
-/
namespace DPF.Shift

abbrev Z := Nat → Bool
abbrev Y := List Nat → Bool
abbrev C := Y → Bool
abbrev S := Nat → C
abbrev Bits := List Bool

def zero : C := fun _ => false
def plus (f g : C) : C := fun y => f y ^^ g y
def times (f g : C) : C := fun y => f y && g y
def zz : S := fun _ => zero
def add (a b : S) : S := fun n => plus (a n) (b n)
def scale (f : C) (a : S) : S := fun n => times f (a n)
def delay (a : S) : S
  | 0 => zero
  | n+1 => a n
def lin (b : Bool) (s : S) : S := if b then s else zz

def atBits : Bits → S → S
  | [], _ => zz
  | b::bs, s => add (lin b s) (delay (atBits bs s))

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
local instance : Std.Commutative add := ⟨by
  intro a b
  funext n y
  exact Bool.xor_comm _ _⟩
local instance : Std.Associative add := ⟨by
  intro a b c
  funext n y
  exact Bool.xor_assoc _ _ _⟩

theorem add_switch (a b c d : S) :
    add (add a b) (add c d) = add (add a c) (add b d) := by ac_rfl

@[simp] theorem add_zz (a : S) : add a zz = a := by
  funext n y
  exact Bool.xor_false _
@[simp] theorem zz_add (a : S) : add zz a = a := by
  funext n y
  exact Bool.false_xor _
@[simp] theorem add_self (a : S) : add a a = zz := by
  funext n y
  exact Bool.xor_self _
@[simp] theorem delay_zz : delay zz = zz := by
  funext n; cases n <;> rfl
theorem delay_add (a b : S) : delay (add a b) = add (delay a) (delay b) := by
  funext n; cases n <;> rfl
@[simp] theorem scale_zz (f : C) : scale f zz = zz := by
  funext n y; exact Bool.and_false _
theorem scale_add (f : C) (a b : S) : scale f (add a b) = add (scale f a) (scale f b) := by
  funext n y; exact Bool.and_xor_distrib_left _ _ _
theorem scale_delay (f : C) (a : S) : scale f (delay a) = delay (scale f a) := by
  funext n y; cases n
  · exact Bool.and_false _
  · rfl
@[simp] theorem atBits_zz (bs : Bits) : atBits bs zz = zz := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [atBits, ih, lin]
theorem atBits_add (bs : Bits) (s t : S) :
    atBits bs (add s t) = add (atBits bs s) (atBits bs t) := by
  induction bs with
  | nil => simp [atBits]
  | cons b bs ih =>
    cases b <;> simp [atBits, lin, ih, delay_add, add_switch s t]
theorem atBits_delay (bs : Bits) (s : S) :
    atBits bs (delay s) = delay (atBits bs s) := by
  induction bs with
  | nil => simp [atBits]
  | cons b bs ih => cases b <;> simp [atBits, lin, ih, delay_add]
theorem atBits_scale (bs : Bits) (f : C) (s : S) :
    atBits bs (scale f s) = scale f (atBits bs s) := by
  induction bs with
  | nil => simp [atBits]
  | cons b bs ih => cases b <;> simp [atBits, lin, ih, scale_add, scale_delay]
theorem atBits_comm (a b : Bits) (s : S) :
    atBits a (atBits b s) = atBits b (atBits a s) := by
  induction a with
  | nil => simp [atBits]
  | cons x xs ih => cases x <;> simp [atBits, lin, ih, atBits_add, atBits_delay]

structure Closed (p : C → Prop) : Prop where
  zero : p DPF.Shift.zero
  add : ∀ {a b}, p a → p b → p (plus a b)

variable {p : C → Prop}

theorem keepsFirst (hp : Closed p) (bs : Bits) (s : S) (n : Nat)
    (h : ∀ i < n, p (s i)) : ∀ i < n, p (atBits bs s i) := by
  induction bs with
  | nil => exact fun _ _ => hp.zero
  | cons b bs ih =>
    intro i hi
    apply hp.add
    · cases b
      · exact hp.zero
      · exact h i hi
    · cases i with
      | zero => exact hp.zero
      | succ j => exact ih j (by omega)

theorem dropLower (hp : Closed p) (a b : Bits) (s : S)
    (h : ∀ i, p (add s (delay (add (atBits a s) (atBits b s))) i)) :
    ∀ i, p (s i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have aux : p (delay (add (atBits a s) (atBits b s)) i) := by
      cases i with
      | zero => exact hp.zero
      | succ n =>
        exact hp.add (keepsFirst hp a s _ ih n (by omega)) (keepsFirst hp b s _ ih n (by omega))
    have e := hp.add (h i) aux
    unfold add at e
    have cancel (f g : C) : plus (plus f g) g = f := by
      funext y; simp [plus]
    rw [cancel] at e
    exact e

theorem cancelBits (hp : Closed p) (a b : Bits) (s : S)
    (hlen : a.length = b.length) (hne : a ≠ b)
    (h : ∀ i, p (add (atBits a s) (atBits b s) i)) : ∀ i, p (s i) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [atBits] at h
      rw [add_switch, ← delay_add] at h
      by_cases hxy : x = y
      · subst y
        simp only [add_self, zz_add] at h
        exact ih ys hlen (fun he => hne (by rw [he])) (fun i => h (i+1))
      · have e : add (lin x s) (lin y s) = s := by
          cases x <;> cases y <;> simp_all [lin]
        rw [e] at h
        exact dropLower hp xs ys s h

/-- A homogeneous polynomial in one scalar variable, described using
successive divided differences. The leading coefficient may be zero. -/
def Poly : Nat → (Bits → S) → S → Prop
  | 0, F, c => ∀ x, F x = c
  | n+1, F, c => ∀ b, ∃ q, Poly n q c ∧
        ∀ x, add (F x) (F b) = add (atBits x (q x)) (atBits b (q x))

structure Linear (A : S → S) : Prop where
  ad : ∀ s t, A (add s t) = add (A s) (A t)
  comm : ∀ x s, A (atBits x s) = atBits x (A s)

def affine (A B : S → S) (x : Bits) (s : S) := add (A s) (atBits x (B s))

variable {n : Nat} {F G : Bits → S} {c e : S} {A B : S → S}

theorem affine_linear (ha : Linear A) (hb : Linear B) (x : Bits) :
    Linear (affine A B x) := by
  constructor
  · intro s t
    simp only [affine, ha.ad, hb.ad, atBits_add]
    exact add_switch _ _ _ _
  · intro z s
    simp only [affine, ha.comm, hb.comm, atBits_add]
    rw [atBits_comm x]

theorem poly_map (h : Poly n F c) (ha : Linear A) :
    Poly n (fun x => A (F x)) (A c) := by
  induction n generalizing F with
  | zero => exact fun x => congrArg A (h x)
  | succ n ih =>
    intro b
    obtain ⟨q,hq,he⟩ := h b
    refine ⟨_,ih hq,fun x => ?_⟩
    rw [←ha.ad, he, ha.ad, ha.comm, ha.comm]

theorem poly_lower (h : Poly (n+1) F c) (hg : Poly n G e) :
    Poly (n+1) (fun x => add (F x) (G x)) c := by
  induction n generalizing F G with
  | zero =>
    intro b
    obtain ⟨q,hq,he⟩ := h b
    refine ⟨q,hq,fun x => ?_⟩
    rw [add_switch, hg x, hg b, add_self, add_zz, he]
  | succ n ih =>
    intro b
    obtain ⟨q,hq,he⟩ := h b
    obtain ⟨r,hr,hf⟩ := hg b
    refine ⟨_,ih hq hr,fun x => ?_⟩
    rw [add_switch, he, hf, add_switch, atBits_add, atBits_add]

theorem poly_extend (h : Poly n F c) (ha : Linear A) (hb : Linear B) :
    Poly (n+1) (fun x => affine A B x (F x)) (B c) := by
  intro b
  cases n with
  | zero =>
    refine ⟨fun _ => B c, fun _ => rfl, fun x => ?_⟩
    simp only [affine, h x, h b]
    rw [add_switch, add_self, zz_add]
  | succ n =>
    obtain ⟨q,hq,he⟩ := h b
    have hab := affine_linear ha hb b
    refine ⟨_,poly_lower (poly_map h hb) (poly_map hq hab),fun x => ?_⟩
    have e : add (affine A B x (F x)) (affine A B b (F b)) =
        add (add (atBits x (B (F x))) (atBits b (B (F x))))
          (affine A B b (add (F x) (F b))) := by
      rw [hab.ad, add_switch]
      simp only [affine]
      have cancel (a b c d e : S) :
          add (add a b) (add c d) = add (add b (add a e)) (add e (add c d)) := by
        have heq : add (add b (add a e)) (add e (add c d)) =
            add (add (add a b) (add c d)) (add e e) := by ac_rfl
        rw [heq,add_self,add_zz]
      exact cancel _ _ _ _ _
    rw [e, he, hab.ad, hab.comm, hab.comm, add_switch, atBits_add, atBits_add]

/-- The coefficient class p can be any additive subspace. No scalar
closure assumption is imposed on p. -/
theorem interpolate (hp : Closed p) (b : List Bits)
    (len : Nat) (hnd : b.Nodup) (hs : ∀ x ∈ b, x.length = len)
    (hdeg : n < b.length) (h : Poly n F c) (hc : ∀ x ∈ b, ∀ i, p (F x i)) :
    ∀ i, p (c i) := by
  induction n generalizing b F with
  | zero =>
    cases b with
    | nil => simp at hdeg
    | cons x xs =>
      rw [← h x]
      exact hc x (by simp)
  | succ n ih =>
    cases b with
    | nil => simp at hdeg
    | cons x xs =>
      obtain ⟨q,hq,he⟩ := h x
      obtain ⟨hnot,hxs⟩ := List.nodup_cons.mp hnd
      apply ih (F := q) xs hxs (fun y hy => hs y (List.mem_cons_of_mem x hy)) (by simpa using hdeg) hq
      intro y hy
      apply cancelBits hp y x (q y) ((hs y (List.mem_cons_of_mem x hy)).trans
        (hs x (by simp)).symm) (by intro e; subst y; contradiction)
      rw [← he]
      exact fun i => hp.add (hc y (List.mem_cons_of_mem x hy) i) (hc x (by simp) i)

def allBits : Nat → List Bits
  | 0 => [[]]
  | n+1 => ((allBits n).map (false :: ·)) ++ ((allBits n).map (true :: ·))

theorem allBits_length (m : Nat) : (allBits m).length = 2^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [allBits, ih, Nat.pow_succ, Nat.mul_two]

theorem allBits_shape (m : Nat) : ∀ x ∈ allBits m, x.length = m := by
  induction m with
  | zero => simp [allBits]
  | succ m ih =>
    intro x hx
    simp [allBits] at hx
    rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩ <;> simp [ih y hy]

theorem allBits_nodup (m : Nat) : (allBits m).Nodup := by
  have step (bs : List Bits) (b : Bool) (hn : bs.Nodup) :
      (bs.map (b :: ·)).Nodup := by
    induction bs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨h,ht⟩ := List.nodup_cons.mp hn
      simp [List.nodup_cons,ih ht,h]
  induction m with
  | zero => simp [allBits]
  | succ m ih =>
    rw [allBits, List.nodup_append]
    refine ⟨step _ _ ih, step _ _ ih, ?_⟩
    simp
end DPF.Shift
