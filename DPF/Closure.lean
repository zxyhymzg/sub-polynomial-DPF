import DPF.Split
import DPF.Tree
import DPF.KeyBasis

/-!
两次二方分解和密钥上掩码的闭合性。证明最终子任务仍能作为下一轮输入，
同时给出随机带坐标的有限枚举、密钥坐标的单射和长度界。
-/
namespace DPF.Coordinates
open DPF.Gate

section Mask
variable {X U I J S T : Type} {j : Nat}
variable (w : Layers U X I J S T) (js : List J)
variable (hj : ∀ i, i ∈ js) (hs : ∀ i, i ∈ w.ss) (ht : ∀ i, i ∈ w.tt)
variable (hd : ∀ x s t, Form (js.map (fun i (q : Bits J) => q i)) 2 j
  (fun q => w.D x q s t))

def cross (ss : List S) (tt : List T) := ss.flatMap fun s => tt.map (fun t => (s,t))

theorem cross_size (ss : List S) (tt : List T) :
    (cross ss tt).length = ss.length * tt.length := by
  unfold cross
  induction ss <;> simp_all [Nat.add_mul, Nat.add_comm]

theorem product_full {ss : List S} {tt : List T} (h : ∀ i, i ∈ ss) (k : ∀ i, i ∈ tt) :
    ∀ a, a ∈ cross ss tt := by
  rintro ⟨s,t⟩
  exact List.mem_flatMap.mpr ⟨s, h s, List.mem_map.mpr ⟨t, k t, rfl⟩⟩

include hj hs ht hd in
theorem masked_record (p : Key J (S × T) → Bits J × Bits (S × T))
    (hp : p = Key.first ∨ p = Key.second ∨ p = Key.third) (x : X) :
    Fits (kBasis js (cross w.ss w.tt)) j
      (fun k => (params w).answer x (p k).1 (p k).2) := by
  have aux := kBasis_proj hj (product_full hs ht) p hp
  refine Form.total w.ss
    (fun s k => dot w.tt (fun t => (p k).2 (s,t)) (w.D x (p k).1 s)) ?_
  intro s _
  refine Form.total w.tt (fun t k => (p k).2 (s,t) && w.D x (p k).1 s t) ?_
  intro t _
  apply Form.mask (Poly.atom (aux.2 (s,t)))
  refine (hd x s t).pull (fun k => (p k).1) ?_
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  exact aux.1 i

include hj hs ht hd in
theorem masked_child (x : X) :
    Fits (kBasis js (cross w.ss w.tt)) j
      (fun k => Gate.eval (params w) x k) := by
  exact .add (.add (masked_record w js hj hs ht hd Key.first (by simp) x)
    (masked_record w js hj hs ht hd Key.second (by simp) x))
    (masked_record w js hj hs ht hd Key.third (by simp) x)

end Mask

variable {U X : Type} {j : Nat} {b : List (U → Bool)} {f : U → X → Bool}

theorem indices_full (b : List (U → Bool)) (d : Nat) : ∀ i, i ∈ indices b d :=
  fun i => List.mem_finRange i

/-- 两次 decompose 的查询与重构坐标都是显式的有限下标。选择公开
    函数 B 和 D 在 Gen 之前完成，不依赖秘密与随机带。 -/
theorem step_exists
    (h : Identity (j+2)) (h' : Identity (j+1))
    (l : h.l = List.range (Shift.width (j+2)))
    (l' : h'.l = List.range (Shift.width (j+1)))
    (hf : ∀ x, Fits b (j+2) (fun u => f u x)) :
    ∃ a : DPF.Step U X f, ∃ b' : List (Gate.Key a.J a.K → Bool),
      (∀ x, Fits b' j (fun k => a.child k x)) ∧
      (∀ u v, (∀ g ∈ b', g u = g v) → u = v) ∧
      (∃ l : List a.I, ∀ i, i ∈ l) ∧
      (∃ l : List a.J, ∀ i, i ∈ l) ∧
      (∃ l : List a.K, ∀ i, i ∈ l) ∧
      b'.length ≤ DPF.Size.step (j+2) b.length := by
  let bv := vars b (j+2)
  have hB := fun x => decompose h l (hf x)
  let B := fun x => (hB x).choose
  have hD := fun x s => decompose h' l' (((hB x).choose_spec.2 s).up)
  let w : Layers U X (Q b (j+2)) (Q bv (j+1)) (C b (j+2)) (C bv (j+1)) := {
    ss := cList b (j+2)
    tt := cList bv (j+1)
    mu := mu b (j+2)
    eta := mu bv (j+1)
    left := coeff b (j+2)
    right := coeff bv (j+1)
    D x q s := (hD x s).choose q }
  have h₁ : First w (fun x u => f u x) B := fun u x q => (hB x).choose_spec.1 u q
  have h₂ : Second w B := fun q x a s => (hD x s).choose_spec.1 q a
  let a := Step.ofLayers w (fun x u => f u x) B h₁ h₂
  let js := qList bv (j+1)
  have hj : ∀ i, i ∈ js := indices_full _ _
  have hs : ∀ i, i ∈ w.ss := indices_full _ _
  have ht : ∀ i, i ∈ w.tt := indices_full _ _
  have hk := product_full hs ht
  refine ⟨a, kBasis js (cross w.ss w.tt), ?_, kBasis_covers hj hk,
    ⟨qList b (j+2), indices_full _ _⟩, ⟨js,hj⟩, ⟨_,hk⟩, ?_⟩
  · exact masked_child w js hj hs ht (fun x s t => (hD x s).choose_spec.2 t)
  · have bound : (kBasis js (cross w.ss w.tt)).length ≤ Size.step (j+2) b.length := by
      rw [kBasis_length, cross_size]
      exact vector_size b j
    exact bound

end DPF.Coordinates
