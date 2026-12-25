import DPF.Degree
import DPF.Gate

/-! 每条记录含查询和掩码。以固定顺序列出各个坐标，第三种角色的零记录也占用一份空间。 -/
namespace DPF.Coordinates

open DPF.Gate
variable {J K : Type}

private def recBasis (js : List J) (ks : List K) (p : Key J K → Bits J × Bits K) :
    List (Key J K → Bool) :=
  js.map (fun i x => (p x).1 i) ++ ks.map (fun i x => (p x).2 i)

def kBasis (js : List J) (ks : List K) : List (Key J K → Bool) :=
  recBasis js ks Key.first ++ recBasis js ks Key.second ++ recBasis js ks Key.third

theorem kBasis_length (js : List J) (ks : List K) :
    (kBasis js ks).length = 3 * (js.length + ks.length) := by
  simp only [kBasis,recBasis,List.length_append,List.length_map]
  omega

variable {js : List J} {ks : List K}

theorem kBasis_proj (hj : ∀ j, j ∈ js) (hk : ∀ k, k ∈ ks) (p : Key J K → Bits J × Bits K)
    (hp : p = Key.first ∨ p = Key.second ∨ p = Key.third) :
    (∀ j, (fun k => (p k).1 j) ∈ kBasis js ks) ∧
    (∀ i, (fun k => (p k).2 i) ∈ kBasis js ks) := by
  have lift (f : Key J K → Bool) (h : f ∈ recBasis js ks p) : f ∈ kBasis js ks := by
    unfold kBasis
    rcases hp with rfl | rfl | rfl <;> simp [h]
  constructor
  · intro j
    exact lift _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j,hj j,rfl⟩)))
  · intro i
    exact lift _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,hk i,rfl⟩)))

theorem kBasis_covers (hj : ∀ j, j ∈ js) (hk : ∀ k, k ∈ ks) (u v : Key J K)
    (h : ∀ g ∈ kBasis js ks, g u = g v) : u = v := by
  have eq (p : Key J K → Bits J × Bits K)
      (hp : p = Key.first ∨ p = Key.second ∨ p = Key.third) : p u = p v := by
    obtain ⟨a,b⟩ := kBasis_proj hj hk p hp
    exact Prod.ext (funext fun j => h _ (a j)) (funext fun k => h _ (b k))
  have a := eq Key.first (by simp)
  have b := eq Key.second (by simp)
  have c := eq Key.third (by simp)
  cases u; cases v
  simp only at a b c
  simp [a,b,c]

end DPF.Coordinates
