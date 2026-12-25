import DPF.FastStep
import DPF.Schedule

/-!
# Running the split tree

Charge all repeated uses of a bit separately, even across siblings.
No sharing of intermediate values is needed for the size bound.
-/
namespace DPF.Time
open Gate

variable {U P X : Type} {B : (U → Bool) → Prop}
    {l l' : P → Nat} {g e g' e' : Nat} {s : Scheme P U X}

def Program.weaken (c : Program s B l g e)
    (hl : ∀ p, l p ≤ l' p) (hg : g ≤ g') (he : e ≤ e') :
    Program s B l' g' e' :=
  ⟨c.coin,c.key,fun p => Nat.le_trans (c.size p) (hl p),c.sep,
    fun p q h => (c.emit p q h).more hg,fun p x => (c.run p x).more he,Nat.le_trans c.tape hg⟩

variable [DecidableEq P]

private theorem leaf (p : P) (f : U → X → Bool) (b : List (U → Bool))
    (sep : Separates b) {v e h n : Nat} (hb : b.length ≤ Price v e h)
    (run : ∀ x, Cost (fun g => g ∈ b) n (fun u => f u x)) (hn : 1 ≤ n) :
    Nonempty (Program (give p f) (fun g => g ∈ b)
      (fun q => (Layout.leaf p).load q * Price v e h) n n) := by
  let out (q : P) : List ((q=p → U) → Bool) :=
    if eq : q = p then b.map (fun g k => g (k eq)) else []
  refine ⟨⟨Coins.unit,out,?_,?_,?_,?_,Nat.zero_le _⟩⟩
  · intro q
    change (out q).length ≤ (Layout.leaf p).load q * Price v e h
    by_cases eq : q = p <;> simp [out, Layout.load, eq, hb]
  · intro q a d ha
    funext eq
    apply sep
    intro g hg
    apply ha (fun k => g (k eq))
    simp only [out, dite_eq_left eq]
    exact List.mem_map.mpr ⟨g,hg,rfl⟩
  · intro q g hg
    change g ∈ out q at hg
    unfold out at hg
    split at hg
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
      exact Cost.more (Cost.read (.inl ⟨f,hf,rfl⟩)) hn
    · exact False.elim (List.not_mem_nil hg)
  · intro q x
    by_cases eq : q = p
    · simp only [give,dite_eq_left eq]
      refine (run x).rename (D := fun g => g ∈ out q) (fun k : q=p → U => k eq) ?_
      intro g hg
      simp only [out,dite_eq_left eq]
      exact List.mem_map.mpr ⟨g,hg,rfl⟩
    · simp only [give,dite_eq_right eq]
      exact (Cost.const false).more hn

def work (M h n : Nat) := (n+1)*M^(20*h+8)

private theorem work_pos (M h n : Nat) (hm : 2 ≤ M) : 1 ≤ work M h n :=
  Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

private theorem cost_step {M m n h : Nat} (hm : 2 ≤ M) (hn : m ≤ M*(n*M*M)) :
    work M h m * M^17 ≤ work M (h+1) n ∧
    3 * work M h m + 1 ≤ work M (h+1) n := by
  have h₁ : m+1 ≤ (n+1)*M^3 := by
    rw [Nat.succ_mul]
    have eq : M*(n*M*M) = n*M^3 := by rw [Nat.pow_succ,Nat.pow_two]; ac_rfl
    have pos : 0 < M^3 := Nat.pow_pos (by omega)
    omega
  have gen : work M h m * M^17 ≤ work M (h+1) n := by
    unfold work
    calc
      _ ≤ ((n+1)*M^3*M^(20*h+8))*M^17 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁)
      _ = (n+1)*M^(3+(20*h+8)+17) := by
        rw [Nat.pow_add M (3+(20*h+8)) 17, Nat.pow_add M 3 (20*h+8)]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have a : 4 ≤ M^17 := Nat.le_trans (Nat.pow_le_pow_left hm 2)
    (Nat.pow_le_pow_right (by omega) (by decide))
  have z := Nat.mul_le_mul_left (work M h m) a
  have wp := work_pos M h m hm
  exact ⟨gen,by omega⟩

private theorem charge {M x r w : Nat} (hm : 2 ≤ M) (hx : x ≤ M)
    (hr : r ≤ 7*M) (hw : M ≤ w) :
    w*x^16 + r + 3*w ≤ w*M^17 := by
  have z : 10 ≤ M^16 := Nat.le_trans (show 10 ≤ 2^16 by decide) (Nat.pow_le_pow_left hm _)
  have h₀ := Nat.mul_le_mul_left w (Nat.pow_le_pow_left hx 16)
  have h₁ := Nat.mul_le_mul_left w z
  have h₂ := Nat.mul_le_mul_left (w*M^16) hm
  rw [Nat.pow_succ M 16,← Nat.mul_assoc w (M^16) M]; omega

private theorem three_sum : (mix3 X).apply = (parity roles X).apply := by
  funext y x
  simp [mix3,parity,roles]

/-- The same compiled plan satisfies the key bound and both formula bounds. -/
theorem tree {j v e h M n : Nat} {t : Layout P} {f : U → X → Bool}
    (b : List (U → Bool)) (sep : Separates b)
    (terms : ∀ x, Coordinates.Terms b 3 j n (fun u => f u x))
    (fit : t.fitsDepth h) (levels : 2*h ≤ j) (height : j+1 ≤ 2^v)
    (size : Size.Bound b.length e) (price : Price v e h ≤ M)
    (wide : Shift.width j + 1 ≤ M)
    (budget : ∀ i, i ≤ j → Coordinates.hBudget i ≤ M) (hm : 2 ≤ M) :
    ∃ d : Plan P X U f t, Nonempty (Program d.compile (fun g => g ∈ b)
      (fun p => t.load p * Price v e h) (work M h n) (work M h n)) := by
  induction t generalizing U j h e n with
  | leaf p =>
    have hb : b.length + 1 ≤ Price v e h :=
      size.mono (Nat.le_refl _) (Nat.le_add_right _ _)
    refine ⟨.leaf p, leaf p f b sep (by omega) ?_ (work_pos _ _ _ hm)⟩
    intro x
    apply (terms_cost (terms x)).more
    calc
      _ ≤ (n+1)*M*M^3*M^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ wide)
          (Nat.pow_le_pow_left (Nat.le_trans hb price) _)) (Nat.pow_le_pow_left hm 3)
      _ = (n+1)*M^7 := by rw [show 7=1+3+3 by decide, Nat.pow_add M (1+3),
        Nat.pow_add M 1, Nat.pow_one]; ac_rfl
      _ ≤ work M h n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  | node c ih =>
    cases h with
    | zero => exact False.elim fit
    | succ h =>
      obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
      obtain ⟨a,b',hf,sep',hlen,hgen,is,js,ks,hi,hj,hk,l₁,l₂,l₃⟩ :=
        Time.counted_step (F := f) terms
      let u := e+(4*v+7)
      let count := b'.length * (n * Coordinates.hBudget (k+2) * Coordinates.hBudget (k+1))
      have next : Size.Bound b'.length u :=
        (Size.step_bound size height).mono hlen (Nat.le_refl _)
      rw [price_succ] at price
      have bsize : b'.length + 1 ≤ Price v u h :=
        next.mono (Nat.le_refl _) (Nat.le_add_right _ _)
      have w : Shift.width k + 1 ≤ M := by
        rw [Shift.width_pow] at wide ⊢
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) wide
      have step := fun i => ih i (f := a.child) b' sep' hf (h := h) (fit i)
        (by omega) (by omega) next price w (fun l hl => budget l (by omega))
      let sub := fun i => (step i).choose
      let coin := Coins.tape is hi js hj ks hk
      have comp := parallel (B := fun g => g ∈ b) roles roles_all (Gate.gen a.par)
        coin (show 1 ≤ (Shift.width (k+2)+1)^16 from Nat.pow_pos (by omega))
        (fun _ g => g ∈ b') hgen (fun i => (sub i).compile)
        (fun i p => (c i).load p * Price v u h)
        (fun i => Classical.choice (step i).choose_spec)
      have card : count ≤ M*(n*M*M) :=
        Nat.mul_le_mul (Nat.le_trans (Nat.le_succ _) (Nat.le_trans bsize price))
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (budget _ (by omega))) (budget _ (by omega)))
      have costs := cost_step (h := h) hm card
      have single : Size.step (k+2) b.length + 1 ≤ Price v u h :=
        (Size.step_bound size height).mono (Nat.le_refl _) (Nat.le_add_right _ _)
      have taps : coin.ids.length ≤ 7*M := by
        simp only [coin,Coins.tape,Coins.pair,Coins.raw,List.length_append,List.length_map]
        unfold u at single
        omega
      have enough : M ≤ work M h count := by
        have low : M^1 ≤ M^(20*h+8) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_one] at low
        exact Nat.le_trans low (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      refine ⟨.node a sub,?_⟩
      rw [Plan.compile,three_sum]
      refine ⟨(Classical.choice comp).weaken ?_ ?_ ?_⟩
      · intro p
        rw [Layout.load,price_succ,budget_scale]
        exact Nat.le_refl _
      · exact Nat.le_trans (charge hm wide taps enough) costs.1
      · exact costs.2

end DPF.Time
