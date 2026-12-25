import DPF.Outer

/-!
使用求值空间的乘积封闭性证明 DPF 正确性。
空间只按求值向量定义，点 none 表示秘密坐标，some i 表示第 i 个公开坐标。
每个因子只消耗一个单位的极点阶数预算。
-/
namespace DPF
open Gate

variable {I X U L A W R D : Type}

structure ProductSpace (s : Space I W L) (N : Nat) where
  unit : Bits W
  flag : W
  unitBit : unit flag = true
  mul : Bits W → Bits W → Bits W
  mul_one : ∀ x, mul unit x = x
  mul_zero : ∀ x, mul zero x = zero
  zero_right : ∀ x, mul x zero = zero
  level : Nat → (Option I → Bits W) → Prop
  constant : level 0 (fun _ => unit)
  product : ∀ {n f g}, level 1 f → level n g → level (n+1) (fun i => mul (f i) (g i))
  represent : ∀ {n f}, n ≤ N → level n f →
    ∃ v, (∀ i w, f (some i) w = s.row (i,w) v) ∧ s.secret v = f none flag

variable {s : Space I W L} {N : Nat} (sp : ProductSpace s N)

def ProductSpace.fold (ls : List D) (f : D → Bits W) : Bits W :=
  ls.foldr (fun j z => sp.mul (f j) z) sp.unit

/-- 乘积成员关系的归纳证明，不要求不同因子使用不同坐标。 -/
theorem ProductSpace.closure (ls : List D) (f : D → Option I → Bits W)
    (good : ∀ j ∈ ls, sp.level 1 (f j)) :
    sp.level ls.length (fun i => sp.fold ls (fun j => f j i)) := by
  induction ls with
  | nil => exact sp.constant
  | cons j l ih =>
    exact sp.product (good j (by simp)) (ih (fun a ha => good a (List.mem_cons_of_mem j ha)))

/-- 匹配时所有因子为 1。不匹配时只需有一个零因子，其余可取任意域元素。 -/
theorem ProductSpace.atSecret (ls : List D) (f : D → Bits W)
    (truth : D → Bool) (hz : ∀ j ∈ ls, truth j = false → f j = zero)
    (hu : ls.all truth = true → ∀ j ∈ ls, f j = sp.unit) :
    sp.fold ls f = if ls.all truth then sp.unit else zero := by
  cases h : ls.all truth with
  | true =>
    have all := hu h
    clear hu h hz
    induction ls with
    | nil => rfl
    | cons j l ih =>
      change sp.mul (f j) (sp.fold l f) = sp.unit
      rw [all j (by simp), sp.mul_one]
      exact ih (fun a ha => all a (List.mem_cons_of_mem _ ha))
  | false =>
    clear hu
    change sp.fold ls f = zero
    induction ls with
    | nil => simp at h
    | cons j l ih =>
      change sp.mul (f j) (sp.fold l f) = zero
      cases he : truth j with
      | false => rw [hz j (by simp) he, sp.mul_zero]
      | true =>
        simp only [List.all_cons, he, Bool.true_and] at h
        rw [ih (fun a ha => hz a (List.mem_cons_of_mem _ ha)) h, sp.zero_right]

/-- 有序因子可取为每个数字同其余字母的归一化差。
    这里 openValue 表示编码前的地址，地址的第 0 个点不发给任何人。 -/
def slot (c : Masks U R I A) (openValue : U → Bits A) (u : U) (r : Bits R) :
    Option I → Bits A
  | none => openValue u
  | some i => c.enc u r i

structure Factors (c : Masks U R I A) (sp : ProductSpace s N) (D X : Type) where
  openValue : U → Bits A
  positions : X → List D
  len : ∀ x, (positions x).length ≤ N
  factor : X → D → Bits A → Bits W
  agrees : U → X → D → Bool
  miss : ∀ u x j, j ∈ positions x → agrees u x j = false →
    factor x j (openValue u) = zero
  hit : ∀ u x, (positions x).all (agrees u x) = true →
    ∀ j ∈ positions x, factor x j (openValue u) = sp.unit
  affine : ∀ u r x j, j ∈ positions x →
    sp.level 1 (fun i => factor x j (slot c openValue u r i))

variable {c : Masks U R I A} {sp : ProductSpace s N} (f : Factors c sp D X)

def Factors.test (x : X) (y : Bits A) : Bits W :=
  sp.fold (f.positions x) (fun j => f.factor x j y)

theorem Factors.fits (target : U → X → Bool)
    (matchAll : ∀ u x, (f.positions x).all (f.agrees u x) = target u x) :
    Fits c s f.test target := by
  intro u r x
  let g := fun j i => f.factor x j (slot c f.openValue u r i)
  have e := sp.closure (f.positions x) g (f.affine u r x)
  obtain ⟨v, eq, at0⟩ := sp.represent (f.len x) e
  refine ⟨v,eq,?_⟩
  change s.secret v = sp.fold (f.positions x) (fun j => f.factor x j (f.openValue u)) sp.flag at at0
  rw [at0, sp.atSecret _ _ (f.agrees u x) (f.miss u x) (f.hit u x), matchAll]
  cases h : target u x
  · rfl
  · exact sp.unitBit

/-- 用额外地址 none 隐藏零载荷。 -/
def address (u : X × Bool) : Option X := if u.2 then some u.1 else none

theorem address_correct [DecidableEq X] (u : X × Bool) (x : X) :
    decide (address u = some x) = point u x := by
  rcases u with ⟨a,b⟩
  cases b <;> simp [point,address]

/-- 对剩余字母逐个作排除性检测，形式化拉格朗日乘积在网格上的取值。 -/
theorem grid [DecidableEq X] {B M : Type} [DecidableEq M]
    (repr : Option X → B → M) (inj : ∀ u v, repr u = repr v → u = v)
    (positions : X → List (B × M))
    (member : ∀ x j z, (j,z) ∈ positions x ↔ z ≠ repr (some x) j)
    (u : X × Bool) (x : X) :
    (positions x).all (fun j => decide (repr (address u) j.1 ≠ j.2)) = point u x := by
  rw [← address_correct]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, decide_eq_true_iff]
  constructor
  · intro h
    apply inj
    funext j
    by_cases e : repr (address u) j = repr (some x) j
    · exact e
    · have p := h (j,repr (address u) j) ((member x j _).mpr e)
      simp at p
  · intro e j hj
    rw [e, decide_eq_true_iff]
    exact Ne.symm ((member x j.1 j.2).mp hj)

end DPF
