import DPF.Bridge

/-!
有限坐标上的布尔多项式。b 是可用的坐标函数列表。把次数 ≤ d 的
有序乘积全部列出即可得到长度 ≤ (1+|b|)^d 的向量，允许重复坐标。
这种宽松的编码不依赖去重，且仍满足证明中的维度估计。
-/
namespace DPF.Coordinates
open DPF.Gate
variable {U I J K : Type} {b : List (U → Bool)} {d e : Nat} {f g : U → Bool}

def times : List (U → Bool) → U → Bool
  | [], _ => true
  | a :: l, u => a u && times l u

theorem times_append (l t : List (U → Bool)) (u : U) :
    times (l ++ t) u = (times l u && times t u) := by
  induction l <;> simp_all [times, Bool.and_assoc]

/-- span 的生成元是至多 d 个坐标函数构成的乘积。 -/
inductive Poly (b : List (U → Bool)) (d : Nat) : (U → Bool) → Prop
  | mon (l : List (U → Bool)) (len : l.length ≤ d) (ok : ∀ a ∈ l, a ∈ b) :
      Poly b d (times l)
  | zero : Poly b d (fun _ => false)
  | add {f g : U → Bool} : Poly b d f → Poly b d g → Poly b d (fun u => f u ^^ g u)

theorem Poly.one : Poly b d (fun _ => true) :=
  .mon [] (by simp) (by simp)

theorem Poly.atom (ha : f ∈ b) : Poly b 1 f := by
  have h : times [f] = f := by funext u; simp [times]
  exact h ▸ Poly.mon [f] (by simp) (by simpa using ha)

theorem Poly.up (hf : Poly b d f) (h : d ≤ e) : Poly b e f := by
  induction hf with
  | mon l len ok => exact .mon l (Nat.le_trans len h) ok
  | zero => exact .zero
  | add _ _ ih il => exact .add ih il

theorem Poly.scale (a : Bool) (hf : Poly b d f) : Poly b d (fun u => a && f u) := by
  cases a <;> simp only [Bool.false_and, Bool.true_and]
  · exact .zero
  · exact hf

theorem Poly.mul (hf : Poly b d f) (hg : Poly b e g) :
    Poly b (d+e) (fun u => f u && g u) := by
  induction hf with
  | zero => simp only [Bool.false_and]; exact .zero
  | add _ _ ih il => simp only [Bool.and_xor_distrib_right]; exact .add ih il
  | mon l len ok =>
    induction hg with
    | zero => simp only [Bool.and_false]; exact .zero
    | add _ _ ih il => simp only [Bool.and_xor_distrib_left]; exact .add ih il
    | mon t len' ok' =>
      have eq : (fun u => times l u && times t u) = times (l ++ t) :=
        funext fun u => (times_append l t u).symm
      rw [eq]
      exact .mon _ (by rw [List.length_append]; omega)
        (fun a ha => (List.mem_append.mp ha).elim (ok a) (ok' a))

theorem Poly.total {A : Type} (l : List A) (F : A → U → Bool)
    (h : ∀ a ∈ l, Poly b d (F a)) :
    Poly b d (fun u => Coordinates.total l (fun a => F a u)) := by
  induction l with
  | nil => exact .zero
  | cons i l ih =>
    exact .add (h i (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))

theorem Poly.cut {z : U → Shift.Z} (hz : ∀ i, Poly b d (fun u => z u i))
    (k : Nat) (A : List Nat) : Poly b (d*k) (fun u => cutMon k (z u) A) := by
  have mono (l : List Nat) : Poly b (d*l.length) (fun u => Shift.mon l (z u)) := by
    induction l with
    | nil => exact .one
    | cons i l ih =>
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
      exact (hz i).mul ih
  by_cases h : A.length ≤ k
  · simp only [cutMon, h, ↓reduceIte]
    exact (mono A).up (Nat.mul_le_mul_left d h)
  · simp only [cutMon, h, ↓reduceIte]; exact .zero

/-- 为每个有序乘积保留一个位置。 -/
def basis (b : List (U → Bool)) : Nat → List (U → Bool)
  | 0 => [fun _ => true]
  | n + 1 => (fun _ => true) :: b.flatMap fun a =>
      (basis b n).map (fun g u => a u && g u)

theorem basis_size (b : List (U → Bool)) (n : Nat) :
    (basis b n).length ≤ (1+b.length)^n := by
  induction n with
  | zero => simp [basis]
  | succ n ih =>
    have flat (l : List (U → Bool)) :
        (l.flatMap fun a => (basis b n).map (fun g u => a u && g u)).length =
        l.length * (basis b n).length := by
      induction l <;> simp_all only [List.flatMap_nil, List.length_nil, Nat.zero_mul,
        List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
        Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [basis, List.length_cons, flat, Nat.pow_succ, Nat.mul_add, Nat.mul_one,
      Nat.mul_comm _ b.length]
    have one : 0 < (1+b.length)^n := Nat.pow_pos (by omega)
    have h := Nat.mul_le_mul_left b.length ih
    omega

theorem basis_complete (l : List (U → Bool)) (len : l.length ≤ d)
    (ok : ∀ a ∈ l, a ∈ b) : times l ∈ basis b d := by
  induction l generalizing d with
  | nil => cases d <;> simp [basis, show times ([] : List (U → Bool)) = (fun _ => true) from rfl]
  | cons a l ih =>
    cases d with
    | zero => simp at len
    | succ d =>
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, ok _ (by simp), ?_⟩)
      exact List.mem_map.mpr ⟨times l, ih (by simpa using len)
        (fun x hx => ok x (List.mem_cons_of_mem a hx)), rfl⟩

abbrev Index (b : List (U → Bool)) (d : Nat) := Fin (basis b d).length

def lift (b : List (U → Bool)) (d : Nat) (u : U) : Bits (Index b d) :=
  fun i => (basis b d).get i u

def indices (b : List (U → Bool)) (d : Nat) := List.finRange (basis b d).length

theorem dot_select {A : Type} [DecidableEq A] (l : List A) (i : A) (v : Bits A)
    (h : l.Nodup) :
    dot l v (fun j => decide (j = i)) = (if i ∈ l then v i else false) := by
  induction l with
  | nil => simp [dot, total]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    change Bool.xor (v a && decide (a = i)) (dot l v (fun j => decide (j = i))) = _
    rw [ih hl]
    by_cases he : a = i
    · subst a; simp [ha]
    · simp [he, Ne.symm he]

theorem Poly.coefficients (hf : Poly b d f) :
    ∃ v : Bits (Index b d), ∀ u, dot (indices b d) (lift b d u) v = f u := by
  induction hf with
  | zero => exact ⟨fun _ => false, fun _ => dot_zero _ _⟩
  | add _ _ ih il =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨z, hz⟩ := il
    exact ⟨Gate.add a z, fun u => by rw [dot_add_right, ha, hz]⟩
  | mon l len ok =>
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (basis_complete l len ok)
    let j : Index b d := ⟨i,hi⟩
    refine ⟨fun a => decide (a = j), fun u => ?_⟩
    rw [indices, dot_select _ j _ (List.nodup_finRange _), ite_eq_left (List.mem_finRange j)]
    change (basis b d)[i] u = _
    rw [e]

end DPF.Coordinates
