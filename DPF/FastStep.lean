import DPF.Formula
import DPF.ShiftCount

/-!
# Formula sizes for one ternary split

A query or coefficient coordinate is a monomial. A second-round coordinate
therefore needs only the first-round bits occurring in that monomial.
For evaluation we use the dense coefficient vector of each cubic factor.
-/
namespace DPF.Time
open Gate Coordinates

variable {U V X : Type} {B : (V → Bool) → Prop} {b : List (U → Bool)}
  {d n j m : Nat} {f : U → Bool}

private theorem basis_cost (p : V → U) (hm : 1 ≤ m)
    (h : ∀ g ∈ b, Cost B m (fun v => g (p v))) (d : Nat) :
    ∀ g ∈ basis b d, Cost B ((d+1)*m) (fun v => g (p v)) := by
  induction d with
  | zero =>
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact (Cost.const true).more (by simpa)
  | succ d ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hx
    · exact (Cost.const true).more (Nat.mul_pos (by omega) hm)
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨g, hmem, rfl⟩ := List.mem_map.mp hx
    rw [Nat.succ_mul, Nat.add_comm]
    exact (h a ha).and (ih _ hmem)

private theorem lift_cost (p : V → U) (hm : 1 ≤ m)
    (h : ∀ g ∈ b, Cost B m (fun v => g (p v))) (d : Nat) (i : Index b d) :
    Cost B ((d+1)*m) (fun v => lift b d (p v) i) :=
  basis_cost p hm h d _ (List.get_mem _ i)

private theorem dot_cost {I : Type} (l : List I) (q : V → Bits I) (c : Bits I)
    (h : ∀ i, Cost B n (fun v => q v i)) :
    Cost B (l.length*(n+1)+1) (fun v => dot l (q v) c) := by
  induction l with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact .const false
  | cons i l ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm _ (n+1), Nat.add_assoc]
    exact ((h i).and (.const (c i))).xor ih

private theorem cubic_cost (hf : Poly b 3 f) :
    Cost (fun g => g ∈ b) (6 * (b.length+1)^3) f := by
  obtain ⟨c, hc⟩ := hf.coefficients
  rw [← funext hc]
  have h := dot_cost (indices b 3) (lift b 3) c
    (lift_cost id (Nat.le_refl 1) (B := fun g => g ∈ b) (fun g hg => .read hg) 3)
  have len := indices_bound b 3
  have pos : 1 ≤ (b.length+1)^3 := Nat.pow_pos (by omega)
  exact h.more (by omega)

private theorem product_cost (l : List (U → Bool)) (ok : ∀ g ∈ l, Poly b 3 g) :
    Cost (fun g => g ∈ b) (l.length * (6 * (b.length+1)^3) + 1) (times l) := by
  induction l with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact .const true
  | cons g l ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm _ (6 * _), Nat.add_assoc]
    exact (cubic_cost (ok _ (by simp))).and (ih (fun f hf => ok _ (List.mem_cons_of_mem g hf)))

/-- Zero terms can be dropped before forming the XOR. -/
private theorem terms_or_zero (hf : Terms b 3 j n f) :
    Cost (fun g => g ∈ b) (n * ((Shift.width j+1) * (b.length+1)^3 * 8)) f ∨
      f = fun _ => false := by
  induction hf with
  | term l len ok =>
    left
    have bound := Nat.mul_le_mul_right ((b.length+1)^3) len
    have pos : 1 ≤ (b.length+1)^3 := Nat.pow_pos (by omega)
    apply (product_cost l ok).more
    rw [Nat.one_mul, Nat.succ_mul (Shift.width j), Nat.mul_left_comm l.length 6]
    omega
  | zero => exact Or.inr rfl
  | @add n m f g _ _ ih il =>
    rw [Nat.add_mul]
    rcases ih with ih | rfl <;> rcases il with il | rfl
    · exact .inl (ih.xor il)
    · simp only [Bool.xor_false]; exact .inl (ih.more (Nat.le_add_right _ _))
    · simp only [Bool.false_xor]; exact .inl (il.more (Nat.le_add_left _ _))
    · exact .inr rfl

/-- Bound for evaluating one public output coordinate on the input bits b. -/
theorem terms_cost (hf : Terms b 3 j n f) :
    Cost (fun g => g ∈ b) ((n+1) * (Shift.width j+1) * (b.length+1)^3 * 8) f := by
  rw [Nat.mul_assoc (n+1), Nat.mul_assoc (n+1)]
  rcases terms_or_zero hf with h | rfl
  · exact h.more (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · exact (Cost.const false).more (Nat.mul_pos (by omega)
      (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (by decide)))

/-- Four kinds of monomials occur in the two rounds. The bound leaves
room for the mask and the XOR in the shifted first-round query. -/
private theorem degrees (j : Nat) :
    let W := Shift.width (j+2) + 1
    3 * Shift.indexBound (j+2) + 2 ≤ W^4 ∧
    3 * Shift.indexBound (j+1) + 1 ≤ W^4 ∧
    3 * (j+2) + 1 ≤ W^4 ∧
    3 * (j+1) + 1 ≤ W^4 ∧
    1 + (W^4 + W^8) ≤ W^16 := by
  intro W
  have hw : j+3 ≤ W := by
    unfold W
    rw [Shift.width_pow]
    exact Nat.le_of_lt Nat.lt_two_pow_self
  have hp : 0 < W := by omega
  have sq : W ≤ W^2 := Nat.le_self_pow (by decide) _
  have small : 3 * W^2 + 2 ≤ W^4 := by
    have hx : 9 ≤ W^2 := Nat.pow_le_pow_left (show 3 ≤ W by omega) 2
    have h := Nat.mul_le_mul_right (W^2) hx
    rw [← Nat.pow_add, show 2+2=4 by rfl] at h
    omega
  have ha := Nat.le_trans (Shift.index_le (j+2)) (Nat.pow_le_pow_left hw _)
  have hb := Nat.le_trans (Shift.index_le (j+1))
    (Nat.pow_le_pow_left (show j+1+1 ≤ W by omega) _)
  have hc : W^4 ≤ W^8 := Nat.pow_le_pow_right hp (by decide)
  have hd : 3 ≤ W^8 := Nat.le_trans (by omega : 3 ≤ W) (Nat.le_self_pow (by decide) _)
  have he := Nat.mul_le_mul_right (W^8) hd
  rw [← Nat.pow_add, show 8+8=16 by rfl] at he
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

variable {I J K : Type}

/-- A child receives three records, each consisting of a second query
and a masked coefficient vector. The last child has a zero record. -/
private theorem records (js : List J) (ks : List K)
    (k : V → Key J K)
    (a : ∀ i, Cost B m (fun v => (k v).first.1 i))
    (b : ∀ i, Cost B m (fun v => (k v).first.2 i))
    (c : ∀ i, Cost B m (fun v => (k v).second.1 i))
    (d : ∀ i, Cost B m (fun v => (k v).second.2 i))
    (e : ∀ i, Cost B m (fun v => (k v).third.1 i))
    (f : ∀ i, Cost B m (fun v => (k v).third.2 i)) :
    ∀ g ∈ kBasis js ks, Cost B m (fun v => g (k v)) := by
  intro g hg
  have proj (p : Key J K → Bits J × Bits K)
      (left : ∀ i, Cost B m (fun v => (p (k v)).1 i))
      (right : ∀ i, Cost B m (fun v => (p (k v)).2 i))
      (h : g ∈ js.map (fun i x => (p x).1 i) ++ ks.map (fun i x => (p x).2 i)) :
      Cost B m (fun v => g (k v)) := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact left i
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact right i
  rcases List.mem_append.mp hg with h | h
  · exact (List.mem_append.mp h).elim (proj Key.first a b) (proj Key.second c d)
  · exact proj Key.third e f h

private theorem wire_cost (b : List (U → Bool)) (i : Wire I J K) :
    Cost (inputs b) 1 (fun t : U × Tape I J K => wire t.2 i) :=
  .read (.inr ⟨i, rfl⟩)

private theorem assemble_records (p : Params U X I J K) (js : List J) (ks : List K)
    (hp : 1 ≤ m)
    (a' : ∀ i, Cost (inputs b) m
      (fun t : U × Tape I J K => add t.2.a (p.eta t.2.q) i))
    (b' : ∀ i, Cost (inputs b) m
      (fun t : U × Tape I J K => add t.2.b (p.eta (q1 p t.1 t.2.q)) i))
    (m00 : ∀ i, Cost (inputs b) m
      (fun t : U × Tape I J K => add t.2.m00 (p.coeff t.1 t.2.q) i))
    (m01 : ∀ i, Cost (inputs b) m
      (fun t : U × Tape I J K => add t.2.m01 (p.coeff t.1 t.2.q) i))
    (m10 : ∀ i, Cost (inputs b) m
      (fun t : U × Tape I J K => add t.2.m10 (p.coeff t.1 (q1 p t.1 t.2.q)) i))
    (m11 : ∀ i, Cost (inputs b) m
      (fun t : U × Tape I J K => add t.2.m11 (p.coeff t.1 (q1 p t.1 t.2.q)) i)) :
    ∀ i, ∀ g ∈ kBasis js ks, Cost (inputs b) m
      (fun t : U × Tape I J K => g (gen p t.1 t.2 i)) := by
  let w := fun i : Wire I J K => (wire_cost b i).more hp
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact records js ks (fun t : U × Tape I J K => gen p t.1 t.2 0)
      (fun j => w (.inr (.inl j)))
      (fun k => w (.inr (.inr (.inr (.inl k)))))
      (fun j => w (.inr (.inr (.inl j)))) m10 b'
      (fun k => w (.inr (.inr (.inr (.inr (.inr (.inr k)))))))
  · exact records js ks (fun t : U × Tape I J K => gen p t.1 t.2 1)
      (fun j => w (.inr (.inl j))) m00 a'
      (fun k => w (.inr (.inr (.inr (.inr (.inl k)))))) b' m11
  · exact records js ks (fun t : U × Tape I J K => gen p t.1 t.2 2) a' m01
      (fun j => w (.inr (.inr (.inl j))))
      (fun k => w (.inr (.inr (.inr (.inr (.inr (.inl k)))))))
      (fun _ => (Cost.const false).more hp) (fun _ => (Cost.const false).more hp)

private abbrev Q₂ (b : List (U → Bool)) (j : Nat) := Q (vars b (j+2)) (j+1)
private abbrev K₂ (b : List (U → Bool)) (j : Nat) := C b (j+2) × C (vars b (j+2)) (j+1)
private abbrev Coins (b : List (U → Bool)) (j : Nat) := Tape (Q b (j+2)) (Q₂ b j) (K₂ b j)

/-- All of the nontrivial coordinates are XORs of one fresh bit with a
monomial or a product of two monomials. The reconstruction function D
plays no role in generation. -/
private theorem gen_cost (b : List (U → Bool)) (j : Nat)
    (p : Params U X (Q b (j+2)) (Q₂ b j) (K₂ b j))
    (hmu : p.mu = mu b (j+2))
    (heta : p.eta = mu (vars b (j+2)) (j+1))
    (hc : p.coeff = fun u q => outer (coeff b (j+2) u) (coeff (vars b (j+2)) (j+1) q))
    (js : List (Q₂ b j)) (ks : List (K₂ b j)) :
    ∀ i, ∀ g ∈ kBasis js ks, Cost (inputs b) ((Shift.width (j+2) + 1)^16)
      (fun t : U × Coins b j => g (gen p t.1 t.2 i)) := by
  let W := Shift.width (j+2) + 1
  let A := W^4
  have hp : 1 ≤ A := Nat.pow_pos (by unfold W; omega)
  have bounds : 3 * Shift.indexBound (j+2) + 2 ≤ A ∧
      3 * Shift.indexBound (j+1) + 1 ≤ A ∧
      3 * (j+2) + 1 ≤ A ∧ 3 * (j+1) + 1 ≤ A ∧
      1 + (A + A*A) ≤ W^16 := by
    unfold A
    rw [← Nat.pow_add W 4 4]
    exact degrees j
  obtain ⟨h₁, h₂, h₃, h₄, bound⟩ := bounds
  let Z := U × Coins b j
  let free := fun i => wire_cost (I := Q b (j+2)) (J := Q₂ b j) (K := K₂ b j) b i
  have raw : ∀ g ∈ b, Cost (inputs b) 1 (fun t : Z => g t.1) :=
    fun g hg => .read (.inl ⟨g,hg,rfl⟩)
  let q := fun t : Z => t.2.q
  let r := fun t : Z => q1 p t.1 t.2.q
  have base (i) : Cost (inputs b) A (fun t => q t i) := (free (.inl i)).more hp
  have shift (i) : Cost (inputs b) A (fun t => r t i) := by
    simp only [r, q1, hmu]
    exact ((free (.inl i)).xor
      (lift_cost Prod.fst (Nat.le_refl 1) raw _ i)).more (by omega)
  have mon (z : Z → Bits (Q b (j+2)))
      (hz : ∀ i, Cost (inputs b) A (fun t => z t i)) :
      ∀ g ∈ vars b (j+2), Cost (inputs b) A (fun t => g (z t)) := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    exact hz i
  have second (z : Z → Bits (Q b (j+2)))
      (hz : ∀ i, Cost (inputs b) A (fun t => z t i)) (i : Q₂ b j) :
      Cost (inputs b) (A*A) (fun t => p.eta (z t) i) := by
    rw [heta]
    exact (lift_cost z hp (mon z hz) _ i).more (Nat.mul_le_mul_right _ h₂)
  have tensor (z : Z → Bits (Q b (j+2)))
      (hz : ∀ i, Cost (inputs b) A (fun t => z t i)) (i : K₂ b j) :
      Cost (inputs b) (A + A*A) (fun t => p.coeff t.1 (z t) i) := by
    rw [hc]
    exact ((lift_cost Prod.fst (Nat.le_refl 1) raw _ i.1).more (by omega : _ ≤ A)).and
      ((lift_cost z hp (mon z hz) _ i.2).more (Nat.mul_le_mul_right _ h₄))
  have term : 1 + A*A ≤ W^16 := by omega
  exact assemble_records p js ks (by omega : 1 ≤ W^16)
    (fun i => ((free (.inr (.inl i))).xor (second q base i)).more term)
    (fun i => ((free (.inr (.inr (.inl i)))).xor (second r shift i)).more term)
    (fun i => ((free (.inr (.inr (.inr (.inl i))))).xor (tensor q base i)).more bound)
    (fun i => ((free (.inr (.inr (.inr (.inr (.inl i)))))).xor (tensor q base i)).more bound)
    (fun i => ((free (.inr (.inr (.inr (.inr (.inr (.inl i))))))).xor
      (tensor r shift i)).more bound)
    (fun i => ((free (.inr (.inr (.inr (.inr (.inr (.inr i))))))).xor
      (tensor r shift i)).more bound)

/-- The counted split, with bounds on the formulas for child bits and
on the index lists for all seven independent blocks of random bits. -/
theorem counted_step {F : U → X → Bool}
    (hf : ∀ x, Terms b 3 (j+2) n (fun u => F u x)) :
    ∃ a : DPF.Step U X F, ∃ b' : List (Gate.Key a.J a.K → Bool),
      (∀ x, Terms b' 3 j
        (b'.length * (n * hBudget (j+2) * hBudget (j+1))) (fun k => a.child k x)) ∧
      (∀ u v, (∀ g ∈ b', g u = g v) → u = v) ∧
      b'.length ≤ DPF.Size.step (j+2) b.length ∧
      (∀ i, ∀ g ∈ b', Cost (inputs b) ((Shift.width (j+2)+1)^16)
        (fun t : U × Tape a.I a.J a.K => g (gen a.par t.1 t.2 i))) ∧
      ∃ (l : List a.I) (m : List a.J) (k : List a.K),
        (∀ i, i ∈ l) ∧ (∀ i, i ∈ m) ∧ (∀ i, i ∈ k) ∧
        l.length ≤ Size.step (j+2) b.length ∧ m.length ≤ Size.step (j+2) b.length ∧
        k.length ≤ Size.step (j+2) b.length := by
  obtain ⟨h,l,hl⟩ := compact_identity (j+2)
  obtain ⟨h',l',hl'⟩ := compact_identity (j+1)
  let bv := vars b (j+2)
  have hB := fun x => decompose_terms h l (hf x)
  let B := fun x => (hB x).choose
  have hD := fun x s => decompose_terms h' l' (((hB x).choose_spec.2 s).up)
  let w : Layers U X (Q b (j+2)) (Q bv (j+1)) (C b (j+2)) (C bv (j+1)) := {
    ss := cList b (j+2)
    tt := cList bv (j+1)
    mu := mu b (j+2)
    eta := mu bv (j+1)
    left := coeff b (j+2)
    right := coeff bv (j+1)
    D x q s := (hD x s).choose q }
  have h₁ : First w (fun x u => F u x) B := fun u x q => (hB x).choose_spec.1.1 u q
  have h₂ : Second w B := fun q x a s => (hD x s).choose_spec.1.1 q a
  let a := Step.ofLayers w (fun x u => F u x) B h₁ h₂
  let js := qList bv (j+1)
  have hj : ∀ i, i ∈ js := indices_full _ _
  have hs : ∀ i, i ∈ w.ss := indices_full _ _
  have ht : ∀ i, i ∈ w.tt := indices_full _ _
  have hk := product_full hs ht
  have bound : (kBasis js (cross w.ss w.tt)).length ≤ Size.step (j+2) b.length := by
    rw [kBasis_length, cross_size]
    exact vector_size b j
  refine ⟨a, kBasis js (cross w.ss w.tt), ?_, kBasis_covers hj hk, bound, ?_, ?_⟩
  · have hcost := Nat.mul_le_mul (Nat.mul_le_mul_left n hl) hl'
    exact child_terms w js hj hs ht (fun x s t => ((hD x s).choose_spec.2 t).more hcost)
  · exact gen_cost b j (params w) rfl rfl rfl js (cross w.ss w.tt)
  · rw [kBasis_length] at bound
    have hjs : js.length ≤ Size.step (j+2) b.length := by omega
    have hks : (cross w.ss w.tt).length ≤ Size.step (j+2) b.length := by omega
    refine ⟨qList b (j+2), js, cross w.ss w.tt, indices_full _ _, hj, hk,
      ?_, hjs, hks⟩
    -- The first query also fits, since the second query lifts its coordinates.
    have hq := vars_bound b (j+2)
    rw [vars, List.length_map] at hq
    apply Nat.le_trans hq
    have h₂ : Size.query (j+2) b.length ≤
        Size.query (j+2-1) (Size.query (j+2) b.length) :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_self_pow (by unfold Size.k; omega) _)
    unfold Size.step
    omega

end DPF.Time
