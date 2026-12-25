import DPF.Formula
import DPF.Compiler

/-!
Online cost certificates. The generator can read the secret coordinates
and positions on a fixed tape of independent fair bits. The evaluator can
only read its own key. Both use bounded fan-in formulas.
-/
namespace DPF.Time
open Gate

variable {U V W I J K R P X : Type} {B : (U → Bool) → Prop}
  {D : (V → Bool) → Prop} {f : U → Bool} {n m : Nat}

theorem Cost.sub (h : Cost B n f) (p : V → U) (hm : 1 ≤ m)
    (atoms : ∀ g, B g → Cost D m (fun v => g (p v))) :
    Cost D (n*m) (fun v => f (p v)) := by
  induction h with
  | const c => rw [Nat.one_mul]; exact (Cost.const c).more hm
  | read hf => rw [Nat.one_mul]; exact atoms _ hf
  | xor _ _ ih il => rw [Nat.add_mul]; exact ih.xor il
  | and _ _ ih il => rw [Nat.add_mul]; exact ih.and il
  | more _ le ih => exact ih.more (Nat.mul_le_mul_right _ le)

theorem Cost.rename (h : Cost B n f) (p : V → U)
    (atoms : ∀ g, B g → D (fun v => g (p v))) :
    Cost D n (fun v => f (p v)) := by
  simpa only [Nat.mul_one] using h.sub p (Nat.le_refl 1) (D := D)
    (fun g hg => .read (atoms g hg))

theorem Cost.sum (is : List I) (v : I → U → Bool)
    (h : ∀ i ∈ is, Cost B n (v i)) :
    Cost B (is.length*n+1) (fun u => total is (fun i => v i u)) := by
  induction is with
  | nil => simpa using Cost.const (B := B) false
  | cons i is ih =>
    rw [List.length_cons,Nat.succ_mul]
    have e := (h i (by simp)).xor (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))
    exact e.more (by omega)

/-- A coordinate system on the fair random tape. -/
structure Coins (R : Type) where
  Idx : Type
  ids : List Idx
  full : ∀ i, i ∈ ids
  read : R → Bits Idx
  make : Bits Idx → R
  left : ∀ r, make (read r) = r
  right : ∀ x, read (make x) = x

namespace Coins

def unit : Coins Unit :=
  ⟨Empty, [], (fun i => nomatch i), (fun _ i => nomatch i), fun _ => (),
    fun _ => rfl, fun _ => funext fun i => nomatch i⟩

def raw (is : List I) (hi : ∀ i, i ∈ is) : Coins (Bits I) :=
  ⟨I,is,hi,id,id,fun _ => rfl,fun _ => rfl⟩

def pair (a : Coins U) (b : Coins V) : Coins (U × V) where
  Idx := a.Idx ⊕ b.Idx
  ids := a.ids.map Sum.inl ++ b.ids.map Sum.inr
  full := by intro i; cases i <;> simp [a.full,b.full]
  read t := Sum.elim (a.read t.1) (b.read t.2)
  make r := (a.make (fun i => r (.inl i)), b.make (fun i => r (.inr i)))
  left _ := Prod.ext (a.left _) (b.left _)
  right r := by
    funext i
    cases i with
    | inl i => exact congrFun (a.right _) i
    | inr i => exact congrFun (b.right _) i

def bundle {T : I → Type} (is : List I) (hi : ∀ i, i ∈ is) (c : ∀ i, Coins (T i)) :
    Coins (∀ i, T i) where
  Idx := Σ i, (c i).Idx
  ids := is.flatMap fun i => (c i).ids.map (Sigma.mk i)
  full := by
    rintro ⟨i,j⟩
    exact List.mem_flatMap.mpr ⟨i,hi i,List.mem_map.mpr ⟨j,(c i).full j,rfl⟩⟩
  read t i := (c i.1).read (t i.1) i.2
  make r i := (c i).make (fun j => r ⟨i,j⟩)
  left t := funext fun i => (c i).left (t i)
  right t := funext fun i => congrFun ((c i.1).right (fun j => t ⟨i.1,j⟩)) i.2

def tape (is : List I) (hi : ∀ i, i ∈ is) (js : List J) (hj : ∀ i, i ∈ js)
    (ks : List K) (hk : ∀ i, i ∈ ks) : Coins (Tape I J K) :=
  let i := raw is hi
  let j := raw js hj
  let k := raw ks hk
  let c := i.pair (j.pair (j.pair (k.pair (k.pair (k.pair k)))))
  let pack : Tape I J K → _ := fun r => (r.q,r.a,r.b,r.m00,r.m01,r.m10,r.m11)
  let unpack : Bits I × Bits J × Bits J × Bits K × Bits K × Bits K × Bits K → Tape I J K :=
    fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2⟩
  { Idx := Wire I J K
    ids := c.ids
    full := c.full
    read := wire
    make r := unpack (c.make r)
    left r := congrArg unpack (c.left (pack r))
    right r := c.right r }

theorem uniform (r : Coins R) : Uniform R :=
  ⟨r.Idx,r.ids,r.read,r.make,r.full,r.left,r.right⟩

def source (r : Coins R) (B : (U → Bool) → Prop) (f : U × R → Bool) :=
  (∃ g, B g ∧ f = fun t => g t.1) ∨ (∃ i, f = fun t => r.read t.2 i)

end Coins

/-- One certificate contains the same key coordinates for generation
and evaluation. Generation is charged per output bit, evaluation per query. -/
structure Program (s : Scheme P U X) (B : (U → Bool) → Prop)
    (len : P → Nat) (gen eval : Nat) where
  coin : Coins s.Coins
  key : ∀ p, List (s.Key p → Bool)
  size : ∀ p, (key p).length ≤ len p
  sep : ∀ p, Separates (key p)
  emit : ∀ p, ∀ g ∈ key p, Cost (coin.source B) gen
    (fun t => g (s.gen t.1 t.2 p))
  run : ∀ p x, Cost (fun g => g ∈ key p) eval (fun k => s.eval p k x)
  tape : coin.ids.length ≤ gen

def parity (is : List I) (X : Type) : LinearMix I X X where
  apply y x := total is (fun i => y i x)
  zero _ := total_zero _
  add _ _ _ := total_add _ _ _

theorem parallel (is : List I) (hi : ∀ i, i ∈ is)
    (enc : U → R → I → V) (coin : Coins R) (width : 1 ≤ m)
    (inB : I → (V → Bool) → Prop)
    (he : ∀ i g, inB i g → Cost (coin.source B) m (fun t => g (enc t.1 t.2 i)))
    (parts : I → Scheme P V X) (len : I → P → Nat) {e : Nat}
    (prog : ∀ i, Program (parts i) (inB i) (len i) n e) :
    Nonempty (Program (assemble enc parts (parity is X).apply) B
      (fun p => budget is (fun i => len i p)) (n*m + coin.ids.length + is.length*n) (is.length * e + 1)) := by
  let T := fun i => (parts i).Coins
  let c := coin.pair (Coins.bundle (T := T) is hi (fun i => (prog i).coin))
  let keys (p : P) (i : I) :=
    ((prog i).key p).map (fun g (v : ∀ j, (parts j).Key p) => g (v i))
  let ks (p : P) := is.flatMap (keys p)
  have mem (p : P) (i : I) (g) (hg : g ∈ (prog i).key p) :
      (fun v : ∀ j, (parts j).Key p => g (v i)) ∈ ks p :=
    List.mem_flatMap.mpr ⟨i,hi i,List.mem_map.mpr ⟨g,hg,rfl⟩⟩
  refine ⟨⟨c,ks,?_,?_,?_,?_,?_⟩⟩
  · intro p
    suffices ∀ xs : List I, (xs.flatMap (keys p)).length ≤ budget xs (fun i => len i p)
      from this is
    intro xs
    induction xs with
    | nil => simp [budget]
    | cons i xs ih =>
      rw [List.flatMap_cons, List.length_append]
      simp only [budget, List.map_cons,List.sum_cons] at *
      exact Nat.add_le_add (by simpa [keys] using (prog i).size p) ih
  · intro p a b hab
    exact funext fun i => (prog i).sep p _ _ (fun g hg => hab _ (mem p i g hg))
  · intro p g hg
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hg
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    let ρ : U × (R × (∀ i, T i)) → V × (parts i).Coins :=
      fun w => (enc w.1 w.2.1 i, w.2.2 i)
    refine Cost.more (((prog i).emit p u hu).sub ρ width (D := c.source B) ?_) (by omega)
    intro g hg
    rcases hg with ⟨f,hf,rfl⟩ | ⟨j,rfl⟩
    · refine (he i f hf).rename (D := c.source B) (fun w : U × (R × (∀ i, T i)) => (w.1,w.2.1)) ?_
      intro g hg
      rcases hg with ⟨f,hf,rfl⟩ | ⟨j,rfl⟩
      · exact .inl ⟨f,hf,rfl⟩
      · exact .inr ⟨Sum.inl j,rfl⟩
    · exact (Cost.read (B := c.source B) (f := fun w => (prog i).coin.read (w.2.2 i) j)
        (.inr ⟨Sum.inr (Sigma.mk (β := fun k => (prog k).coin.Idx) i j),rfl⟩)).more width
  · intro p x
    refine Cost.sum (n := e) (B := fun g => g ∈ ks p) is (fun i (k : ∀ j, (parts j).Key p) => (parts i).eval p (k i) x) ?_
    intro i _
    exact ((prog i).run p x).rename (D := fun g => g ∈ ks p) (fun k : ∀ j, (parts j).Key p => k i) (mem p i)
  · let child := fun i => ((prog i).coin.ids.map (Sigma.mk (β := fun j => (prog j).coin.Idx) i))
    have hb (xs : List I) : (xs.flatMap child).length ≤ xs.length*n := by
      induction xs with
      | nil => simp
      | cons i xs ih =>
        rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
        exact Nat.add_le_add ih (by simpa [child] using (prog i).tape)
    simp only [c,Coins.pair,Coins.bundle,List.length_append,List.length_map]
    exact Nat.add_le_add (by omega) (hb is)

end DPF.Time
