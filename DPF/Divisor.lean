import Std

/-!
代数几何码的整数参数与线性空间基数。域特征为二。
空间、核的基数是此文件的输入，结论不预设任何非零纤维非空。
-/
namespace DPF.Divisor

def ell (s e m D : Nat) := 2*s^e + m/(4*D)

theorem parameters {s e m D g a : Nat} (hD : 0 < D) (hs : 64*D ≤ s)
    (hm : m+1 = (s-1)*s^e) (hg : g ≤ s^e) (ha : a ≤ m/(4*D)) :
    D * ell s e m D < m ∧ 2*g+a ≤ ell s e m D := by
  have h₁ := Nat.mul_le_mul_right (s^e) (show 63*D ≤ s-1 by omega)
  rw [← hm, Nat.mul_assoc] at h₁
  have h₂ := Nat.mul_div_le m (4*D)
  rw [Nat.mul_assoc] at h₂
  have h₃ : 0 < D*s^e := Nat.mul_pos hD (Nat.pow_pos (by omega))
  unfold ell
  rw [Nat.mul_add, Nat.mul_left_comm D 2]
  omega

/-- 无重复的完整列表给出有限集的基数。 -/
def HasSize (A : Type) (n : Nat) : Prop :=
  ∃ xs : List A, xs.Nodup ∧ (∀ x, x ∈ xs) ∧ xs.length = n

variable {A B X Y : Type} {n m q : Nat}

theorem nodup_map (f : A → B) (inj : ∀ a b, f a = f b → a = b)
    (l : List A) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl⟩
    intro hh
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hh
    exact ha ((inj _ _ he) ▸ hz)

theorem HasSize.transfer (h : HasSize A n) (f : A → B) (g : B → A)
    (left : ∀ a, g (f a) = a) (right : ∀ b, f (g b) = b) : HasSize B n := by
  obtain ⟨xs,hx,ha,hl⟩ := h
  refine ⟨xs.map f, nodup_map f ?_ _ hx, ?_, by simpa using hl⟩
  · intro a b e
    rw [← left a, ← left b, e]
  · intro b
    exact List.mem_map.mpr ⟨g b, ha _, right b⟩

theorem HasSize.prod (h : HasSize A n) (k : HasSize B m) : HasSize (A × B) (n*m) := by
  obtain ⟨xs, hx, ha, rfl⟩ := h
  obtain ⟨ys, hy, hb, rfl⟩ := k
  let block := fun x : A => ys.map (fun y => (x,y))
  have good (l : List A) (hd : l.Nodup) :
      (l.flatMap block).Nodup ∧ (l.flatMap block).length = l.length * ys.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
      obtain ⟨hl,he⟩ := ih ht
      rw [List.flatMap_cons, List.nodup_append, List.length_append, he,
        List.length_cons, Nat.succ_mul, Nat.add_comm]
      refine ⟨⟨nodup_map _ (by simp) ys hy, hl, ?_⟩, by simp [block]⟩
      intro u hu v hv e
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨x,hx',hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
      have he : x = a := (congrArg Prod.fst e).symm
      exact hn (he ▸ hx')
  refine ⟨xs.flatMap block, (good xs hx).1, ?_, (good xs hx).2⟩
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x, ha x, List.mem_map.mpr ⟨y,hb y,rfl⟩⟩

theorem HasSize.vec (h : HasSize A q) (r : Nat) : HasSize (Fin r → A) (q^r) := by
  induction r with
  | zero =>
    let z := fun i : Fin 0 => (nomatch i : A)
    exact ⟨[z], by simp, fun x => by
      have he : x = z := funext fun i => nomatch i
      simp [he], rfl⟩
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    refine (h.prod ih).transfer
      (fun ab => Fin.cases (motive := fun _ : Fin (r+1) => A) ab.1 ab.2)
      (fun v => (v 0, fun i => v i.succ)) ?_ ?_
    · rintro ⟨a,b⟩
      simp
    · intro v
      funext i
      cases i using Fin.cases <;> simp

theorem bool_size : HasSize Bool 2 :=
  ⟨[false,true], by simp, fun x => by cases x <;> simp, rfl⟩

/-- 同样大小的两个有限集合之间的单射必然是满射。 -/
theorem HasSize.onto (h : HasSize A n) (k : HasSize B n)
    (f : A → B) (inj : ∀ a b, f a = f b → a = b) :
    ∀ y, ∃ x, f x = y := by
  obtain ⟨xs,hx,_,nx⟩ := h
  obtain ⟨ys,_,hy,ny⟩ := k
  intro y
  by_cases hm : y ∈ xs.map f
  · obtain ⟨x,_,e⟩ := List.mem_map.mp hm
    exact ⟨x,e⟩
  have nd := List.nodup_cons.mpr ⟨hm,nodup_map f inj xs hx⟩
  have le := nd.length_le_of_subset (l₂ := ys) (fun _ _ => hy _)
  rw [List.length_cons, List.length_map, nx, ny] at le
  omega

/-- 在每个可达输出上选择一个原像。将任意 x 编成它的输出和
    它相对于该原像的差，这个差在核中。由基数相等得此编码为满射。 -/
theorem rr_surjective (f : X → Y) (addX : X → X → X) (addY : Y → Y → Y) (y0 : Y)
    (cancel : ∀ x z, addX (addX x z) z = x)
    (diag : ∀ y, addY y y = y0)
    (lin : ∀ x z, f (addX x z) = addY (f x) (f z))
    {q l g a : Nat} (hq : 0 < q) (hl : 2*g+a ≤ l)
    (space : HasSize X (q^(l+1-g)))
    (ker : HasSize {x : X // f x = y0} (q^(l-a-g)))
    (out : HasSize Y (q^(a+1))) :
    ∀ y, ∃ x, f x = y := by
  have e : q^(a+1)*q^(l-a-g) = q^(l+1-g) := by
    rw [← Nat.pow_add]; congr 1; omega
  have all := out.prod ker
  rw [e] at all
  obtain ⟨ks, _, _, hk⟩ := ker
  have hn : 0 < ks.length := hk ▸ Nat.pow_pos hq
  obtain ⟨k,_⟩ := List.length_pos_iff_exists_mem.mp hn
  classical
  let pick := fun y => if h : ∃ x, f x = y then h.choose else k.val
  have chosen (x : X) : f (pick (f x)) = f x := by
    have h : ∃ z, f z = f x := ⟨x,rfl⟩
    simp only [pick, dite_eq_left h]
    exact h.choose_spec
  let encode : X → Y × {x : X // f x = y0} :=
    fun x => (f x, ⟨addX x (pick (f x)), by rw [lin, chosen, diag]⟩)
  let decode := fun p : Y × {x : X // f x = y0} => addX p.2.val (pick p.1)
  have left (x : X) : decode (encode x) = x := cancel _ _
  have inj (x z : X) (he : encode x = encode z) : x = z := by
    rw [← left x, ← left z, he]
  intro y
  obtain ⟨x,hx⟩ := space.onto all encode inj (y,k)
  exact ⟨x,congrArg Prod.fst hx⟩


/-- 取一个原像 z 后，x ↦ x+z 在目标纤维与零纤维之间给出互逆映射。 -/
theorem fiber_size (f : X → Y) (addX : X → X → X) (addY : Y → Y → Y) (y0 : Y)
    (cancel : ∀ x z, addX (addX x z) z = x) (diag : ∀ y, addY y y = y0)
    (zero_left : ∀ y, addY y0 y = y)
    (lin : ∀ x z, f (addX x z) = addY (f x) (f z))
    (ker : HasSize {x : X // f x = y0} n)
    (y : Y) (hy : ∃ z, f z = y) :
    HasSize {x : X // f x = y} n := by
  obtain ⟨z,hz⟩ := hy
  exact ker.transfer
    (fun x => ⟨addX x.val z, by rw [lin, x.property, hz, zero_left]⟩)
    (fun x => ⟨addX x.val z, by rw [lin, x.property, hz, diag]⟩)
    (fun x => Subtype.ext (cancel x.val z)) (fun x => Subtype.ext (cancel x.val z))

/-- 坐标 0 代表 P₀，其余 a 个坐标代表允许公开的位置。
    除域大小外，计数只需原空间与零纤维的两个 Riemann–Roch 基数公式。 -/
theorem rr_evaluations {s e m D g a q : Nat} (hD : 0 < D) (hs : 64*D ≤ s)
    (hm : m+1 = (s-1)*s^e) (hg : g ≤ s^e) (ha : a ≤ m/(4*D))
    (hq : 0 < q) (field : HasSize A q)
    (f : X → Fin (a+1) → A) (addX : X → X → X) (plus : A → A → A) (z : A)
    (cancel : ∀ x v, addX (addX x v) v = x) (diag : ∀ y, plus y y = z)
    (zero_left : ∀ y, plus z y = y)
    (lin : ∀ x v i, f (addX x v) i = plus (f x i) (f v i))
    (space : HasSize X (q^(ell s e m D+1-g)))
    (ker : HasSize {x : X // f x = fun _ => z} (q^(ell s e m D-a-g))) :
    D * ell s e m D < m ∧
    ∀ y, (∃ x, f x = y) ∧ HasSize {x : X // f x = y} (q^(ell s e m D-a-g)) := by
  let op := fun u v : Fin (a+1) → A => fun i => plus (u i) (v i)
  let o := fun _ : Fin (a+1) => z
  have hd (u) : op u u = o := funext fun i => diag _
  have hl (x v) : f (addX x v) = op (f x) (f v) := funext (lin x v)
  have hz (v) : op o v = v := funext fun i => zero_left _
  obtain ⟨short,large⟩ := parameters hD hs hm hg ha
  have onto := rr_surjective f addX op o cancel hd hl hq large space ker (field.vec (a+1))
  exact ⟨short, fun y => ⟨onto y, fiber_size f addX op o cancel hd hz hl ker y (onto y)⟩⟩

end DPF.Divisor
