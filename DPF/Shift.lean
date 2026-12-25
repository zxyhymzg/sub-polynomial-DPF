import DPF.ShiftLower

/-!
Recursively construct the masked difference identity. The input positions
are given by an ordered list L. Every cyclic summand has the shape
H(A) zᵢ H(B) for L = A ++ [i] ++ B. Advancing by |A|+1 turns the second
cross term into the first cross term of the next summand.
-/
namespace DPF.Shift

abbrev Row := List Nat

def advance : Row → Row
  | [] => []
  | i::is => is ++ [i]
def rot : Nat → Row → Row
  | 0, L => L
  | n+1,L => rot n (advance L)

theorem rot_length (n : Nat) (L : Row) : (rot n L).length = L.length := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih => rw [rot,ih]; cases L <;> simp [advance]

theorem rot_add (a b : Nat) (L : Row) : rot (a+b) L = rot b (rot a L) := by
  induction a generalizing L with
  | zero => simp [rot]
  | succ a ih => rw [Nat.succ_add,rot,rot,ih]

theorem rot_append (A B : Row) : rot A.length (A ++ B) = B ++ A := by
  induction A generalizing B with
  | nil => simp [rot]
  | cons i is ih =>
    simp only [List.length_cons,List.cons_append,rot,advance,List.append_assoc]
    rw [ih]
    simp

theorem rot_mul (L : Row) (m : Nat) : rot (L.length * m) L = L := by
  induction m with
  | zero => simp [rot]
  | succ m ih =>
    rw [Nat.mul_succ,rot_add,ih]
    simpa using rot_append L []

theorem rot_mon (n : Nat) (L : Row) (z : Z) : mon (rot n L) z = mon L z := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [rot,ih]
    cases L with
    | nil => rfl
    | cons i is => simp [advance,mon_append,mon,Bool.and_comm]

theorem split (w : Nat) (L : Row) (h : L.length = 2*w+1) :
    ∃ A i B, L = A ++ (i::B) ∧ A.length = w ∧ B.length = w := by
  have hlen : (L.drop w).length = w+1 := by rw [List.length_drop]; omega
  cases e : L.drop w with
  | nil => simp [e] at hlen
  | cons i B =>
    refine ⟨L.take w,i,B,?_,?_,?_⟩
    · rw [←e,List.take_append_drop]
    · rw [List.length_take]; omega
    · rw [e,List.length_cons] at hlen; omega

def potential (w : Nat) (H : Row → Fn) (L : Row) (z : Z) (y : Y) :=
  mon (L.drop w) z && H (L.take w) z y

def piece (w : Nat) (H : Row → Fn) (L : Row) : Fn :=
  match L.drop w with
  | [] => fun _ _ => false
  | i::B => fun z y => (H (L.take w) z y && H B z y) && z i

def chain (w : Nat) (H : Row → Fn) : Nat → Row → Fn
  | 0,_ => fun _ _ => false
  | n+1,L => fun z y => piece w H L z y ^^ chain w H n (rot (w+1) L) z y

def parity (u : Bool) : Nat → Bool
  | 0 => false
  | n+1 => u ^^ parity u n

theorem parity_odd (u : Bool) (w : Nat) : parity u (2*w+1) = u := by
  induction w with
  | zero => simp [parity]
  | succ w ih =>
    rw [show 2*w.succ+1 = (2*w+1)+1+1 by omega,parity,parity,ih]
    simp

variable {w k d r : Nat} {H : Row → Fn}

theorem piece_bound (hb : ∀ A : Row, A.length = w → Bound k d r (H A))
    (L : Row) (h : L.length = 2*w+1) :
    Bound k (d+d) (r+r+1) (piece w H L) := by
  obtain ⟨A,i,B,rfl,ha,hb'⟩ := split w L h
  simp only [piece,←ha,List.drop_left,List.take_left]
  exact ((hb A ha).and (hb B hb')).and (Bound.coord i)

theorem chain_bound (hb : ∀ A : Row, A.length = w → Bound k d r (H A))
    (n : Nat) (L : Row) (h : L.length = 2*w+1) :
    Bound k (d+d) (r+r+1) (chain w H n L) := by
  induction n generalizing L with
  | zero => exact Bound.zero
  | succ n ih => exact (piece_bound hb L h).xor (ih _ (by rw [rot_length,h]))

private theorem cross (a a' b b' x u v : Bool) (ha : (a' ^^ a) = u) (hb : (b' ^^ b) = v) :
    ((a' && b' && x) ^^ (a && b && x)) =
      (((u && (x && v)) ^^ ((x && v) && a)) ^^ ((u && x) && b)) := by
  subst u v
  cases a <;> cases a' <;> cases b <;> cases b' <;> cases x <;> rfl

theorem piece_delta (he : ∀ A : Row, A.length = w → ∀ z y, delta (H A) z y = mon A z)
    (L : Row) (h : L.length = 2*w+1) (z : Z) (y : Y) :
    delta (piece w H L) z y =
      ((mon L z ^^ potential w H L z y) ^^ potential w H (rot (w+1) L) z y) := by
  obtain ⟨A,i,B,rfl,ha,hb⟩ := split w L h
  have er : rot (w+1) (A ++ (i::B)) = B ++ (A ++ [i]) := by
    simpa [ha] using rot_append (A ++ [i]) B
  have e₁ : (A ++ i::B).take w = A := by rw [←ha,List.take_left]
  have e₂ : (A ++ i::B).drop w = (i::B) := by rw [←ha,List.drop_left]
  have e₃ : (B ++ (A ++ [i])).take w = B := by rw [←hb,List.take_left]
  have e₄ : (B ++ (A ++ [i])).drop w = A ++ [i] := by rw [←hb,List.drop_left]
  rw [er]
  simp only [delta,piece,potential,e₁,e₂,e₃,e₄,mon_append,mon,Bool.and_true]
  exact cross _ _ _ _ _ _ _ (he A ha z y) (he B hb z y)

private theorem telescope (a b c u v : Bool) :
    (((a ^^ b) ^^ c) ^^ ((u ^^ c) ^^ v)) = (((a ^^ u) ^^ b) ^^ v) := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl

theorem chain_delta (he : ∀ A : Row, A.length = w → ∀ z y, delta (H A) z y = mon A z)
    (n : Nat) (L : Row) (h : L.length = 2*w+1) (z : Z) (y : Y) :
    delta (chain w H n L) z y = ((parity (mon L z) n ^^ potential w H L z y) ^^
      potential w H (rot (n*(w+1)) L) z y) := by
  induction n generalizing L with
  | zero => simp [chain,parity,delta,rot]
  | succ n ih =>
    have e : delta (chain w H (n+1) L) z y =
        (delta (piece w H L) z y ^^ delta (chain w H n (rot (w+1) L)) z y) := by
      simp only [chain, delta, Bool.xor_assoc]
      rw [Bool.xor_left_comm (chain _ _ _ _ _ _)]
    rw [e,piece_delta he L h,ih _ (by rw [rot_length,h]),rot_mon,parity,
        Nat.succ_mul,Nat.add_comm (n*(w+1)),rot_add (w+1) (n*(w+1))]
    exact telescope _ _ _ _ _

/-- The difference identity for any number of levels. No restriction on the
bit count, no finite field assumptions, and no distinctness assumption on L. -/
theorem tower (j : Nat) (L : Row) (hl : L.length = width j) :
    ∃ p, Valid (indexBound j) (2^j) j p ∧
      ∀ z y, (eval p z (shift z y) ^^ eval p z y) = mon L z := by
  induction j generalizing L with
  | zero =>
    have h : Hom (indexBound 0) 1 (fun y => y L) := Hom.coord L (by rw [hl]; decide)
    obtain ⟨p,hp,he⟩ := h
    exact ⟨p,hp,fun z y => by rw [he,he]; simp only [shift]; cases y L <;> simp⟩
  | succ j ih =>
    let H : Row → Fn := fun A =>
      if h : A.length = width j then eval (ih A h).choose else fun _ _ => false
    have hb : ∀ A : Row, A.length = width j → Bound (indexBound j) (2^j) j (H A) := by
      intro A ha
      simp only [H,dite_eq_left ha]
      exact ⟨_,(ih A ha).choose_spec.1,fun _ _ => rfl⟩
    have he : ∀ A : Row, A.length = width j → ∀ z y, delta (H A) z y = mon A z := by
      intro A ha
      simp only [H,dite_eq_left ha]
      exact (ih A ha).choose_spec.2
    rw [width] at hl
    have h := chain_bound hb L.length L hl
    rw [show j+j+1 = j+1+j by omega,show 2^j + 2^j = 2^(j+1) by rw [Nat.pow_succ,Nat.mul_two]] at h
    obtain ⟨G,⟨p,hp,hp'⟩,hg⟩ := reduce j h
    refine ⟨p,hp,fun z y => ?_⟩
    rw [hp',hp']
    change delta G z y = _
    rw [hg,chain_delta he _ L hl,rot_mul,hl,parity_odd]
    simp

end DPF.Shift
