import DPF.Polynomial

namespace DPF
open Gate
variable {A B I J K P X : Type}

/-- 固定顺序的布尔坐标唯一确定密钥。长度与输入及随机带无关。 -/
def Separates (l : List (A → Bool)) : Prop :=
  ∀ x y, (∀ g ∈ l, g x = g y) → x = y

def Pack (A : Type) (n : Nat) := ∃ l : List (A → Bool), l.length ≤ n ∧ Separates l

theorem Pack.encode {n : Nat} (h : Pack A n) :
    ∃ f : A → List Bool, (∀ a, (f a).length ≤ n) ∧ (∀ a b, f a = f b → a = b) := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨fun a => l.map (fun g => g a), by intro a; simpa using hl, ?_⟩
  intro a b hab
  exact hs _ _ ((List.map_inj_left.mp hab))

theorem Pack.more {n m : Nat} (h : Pack A n) (e : n ≤ m) : Pack A m := by
  obtain ⟨l,hl,hf⟩ := h
  exact ⟨l,Nat.le_trans hl e,hf⟩

def budget (is : List I) (n : I → Nat) := (is.map n).sum

theorem Pack.combine {T : I → Type} (is : List I) (hi : ∀ i, i ∈ is)
    (n : I → Nat) (h : ∀ i, Pack (T i) (n i)) :
    Pack (∀ i, T i) (budget is n) := by
  let l := fun i => (h i).choose
  let entries := fun i => (l i).map (fun g (v : ∀ j, T j) => g (v i))
  refine ⟨is.flatMap entries, ?_, ?_⟩
  · clear hi
    induction is with
    | nil => simp [budget]
    | cons i is ih =>
      simp only [List.flatMap_cons, List.length_append, budget, List.map_cons, List.sum_cons]
      refine Nat.add_le_add ?_ ih
      unfold entries
      rw [List.length_map]
      exact (h i).choose_spec.1
  · intro x y hy
    funext i
    apply (h i).choose_spec.2
    intro g hg
    exact hy _ (List.mem_flatMap.mpr ⟨i, hi i, List.mem_map.mpr ⟨g,hg,rfl⟩⟩)

theorem budget_scale (is : List I) (n : I → Nat) (b : Nat) :
    budget is (fun i => n i * b) = budget is n * b := by
  induction is with
  | nil => simp [budget]
  | cons i is ih =>
    unfold budget at *
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

/-- 随机带是某个有限比特立方体的可逆编码。 -/
def Uniform (A : Type) :=
  ∃ (I : Type) (is : List I) (enc : A → Bits I) (dec : Bits I → A),
    (∀ i, i ∈ is) ∧ (∀ a, dec (enc a) = a) ∧ (∀ b, enc (dec b) = b)

theorem Uniform.unit : Uniform Unit :=
  ⟨Empty, [], fun _ _ => false, fun _ => (), (fun i => nomatch i), fun _ => rfl,
    fun _ => funext fun i => nomatch i⟩

theorem Uniform.bits (is : List I) (hi : ∀ i, i ∈ is) : Uniform (Bits I) :=
  ⟨I, is, id, id, hi, fun _ => rfl, fun _ => rfl⟩

theorem Uniform.pair (a : Uniform A) (b : Uniform B) : Uniform (A × B) := by
  obtain ⟨I,is,f,g,hi,hl,hr⟩ := a
  obtain ⟨J,js,u,v,hj,vl,vr⟩ := b
  refine ⟨I ⊕ J, is.map Sum.inl ++ js.map Sum.inr,
    fun p => Sum.elim (f p.1) (u p.2),
    fun s => (g fun i => s (.inl i), v fun j => s (.inr j)), ?_, ?_, ?_⟩
  · intro i; cases i <;> simp [hi,hj]
  · intro p; exact Prod.ext (hl _) (vl _)
  · intro s; funext i; cases i with
    | inl i => exact congrFun (hr _) i
    | inr i => exact congrFun (vr _) i

theorem Uniform.ofIso (a : Uniform A) (f : A → B) (g : B → A)
    (fg : ∀ b, f (g b) = b) (gf : ∀ a, g (f a) = a) : Uniform B := by
  obtain ⟨I,is,e,d,h,l,r⟩ := a
  exact ⟨I,is,fun b => e (g b),fun z => f (d z),h,fun b => by simp [l, fg],
    fun z => by simp [gf, r]⟩

theorem Uniform.bundle {T : I → Type} (is : List I) (hi : ∀ i, i ∈ is)
    (h : ∀ i, Uniform (T i)) : Uniform (∀ i, T i) := by
  let J := fun i => (h i).choose
  let js : ∀ i, List (J i) := fun i => (h i).choose_spec.choose
  let f : ∀ i, T i → Bits (J i) := fun i => (h i).choose_spec.choose_spec.choose
  let g : ∀ i, Bits (J i) → T i := fun i => (h i).choose_spec.choose_spec.choose_spec.choose
  have e : ∀ i, (∀ j, j ∈ js i) ∧ (∀ a, g i (f i a) = a) ∧ (∀ b, f i (g i b) = b) :=
    fun i => (h i).choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨Sigma J, is.flatMap (fun i => (js i).map (Sigma.mk i)),
    fun a ij => f ij.1 (a ij.1) ij.2,
    fun b i => g i (fun j => b ⟨i,j⟩), ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩
    exact List.mem_flatMap.mpr ⟨i,hi i,List.mem_map.mpr ⟨j,(e i).1 j,rfl⟩⟩
  · intro a; funext i; exact (e i).2.1 (a i)
  · intro b; funext ij; exact congrFun ((e ij.1).2.2 (fun j => b ⟨ij.1,j⟩)) ij.2

theorem Uniform.tape (i : Uniform (Bits I)) (j : Uniform (Bits J))
    (k : Uniform (Bits K)) : Uniform (Tape I J K) :=
  (i.pair (j.pair (j.pair (k.pair (k.pair (k.pair k)))))).ofIso
    (fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩)
    (fun r => (r.q,r.a,r.b,r.m00,r.m01,r.m10,r.m11))
    (fun _ => rfl) (fun _ => rfl)

theorem Pack.leaf [DecidableEq P] (b : List (A → Bool)) (hb : Separates b)
    (p owner : P) :
    Pack (p = owner → A) (if p = owner then b.length else 0) := by
  by_cases he : p = owner
  · refine ⟨b.map (fun g k => g (k he)), by simp [he], ?_⟩
    intro x y h
    funext _
    exact hb _ _ (fun g hg => h _ (List.mem_map.mpr ⟨g,hg,rfl⟩))
  · exact ⟨[],by simp,fun _ _ _ => funext fun h => False.elim (he h)⟩

end DPF
