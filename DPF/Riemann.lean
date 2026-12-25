import DPF.AG
import DPF.Divisor

/-!
从两个 Riemann–Roch 基数公式推出 AG.Basis.Interpolation。
小空间用 a.mem 1 指定。restriction 的第 0 项是秘密点，余下各项按
所选位置在 ids 中的出现顺序排列。求值满射和纤维等大均为结论。
-/
namespace DPF.AG
open DPF.Gate DPF.Divisor
variable {I W R L X T : Type} {m ℓ D g q : Nat}

namespace Basis
variable (a : Basis I W R L m ℓ D g)

abbrev Small := {f : Option I → Bits W // a.mem 1 f}

def restriction (b : I → Bool) (f : a.Small) :
    Fin ((a.ids.filter b).length + 1) → Bits W :=
  Fin.cases (motive := fun _ => Bits W) (f.val none)
    (fun i => f.val (some ((a.ids.filter b).get i)))

theorem restriction_zero (b : I → Bool) (f : a.Small) :
    a.restriction b f = (fun _ => zero) ↔
    f.val none = zero ∧ ∀ i, b i = true → f.val (some i) = zero := by
  constructor
  · intro h
    refine ⟨congrFun h 0, ?_⟩
    intro i hi
    obtain ⟨n,hn,hen⟩ := List.getElem_of_mem
      (List.mem_filter.mpr ⟨a.idsAll i,hi⟩)
    let j : Fin (a.ids.filter b).length := ⟨n,hn⟩
    have eq := congrFun h j.succ
    change f.val (some ((a.ids.filter b).get j)) = zero at eq
    have hget : (a.ids.filter b).get j = i := hen
    rw [hget] at eq
    exact eq
  · rintro ⟨hz,h⟩
    funext i
    cases i using Fin.cases with
    | zero => exact hz
    | succ j =>
      exact h _ (List.mem_filter.mp (List.get_mem _ j)).2

end Basis

/-- 两个基数分别对应 ℓP∞ 和 ℓP∞−P₀−∑ᵢPᵢ。
    小空间在所有取值点上以求值向量表示，closed 只要求逐点加法封闭。 -/
structure RR (a : Basis I W R L m ℓ D g) (q : Nat) : Prop where
  field : HasSize (Bits W) q
  closed : ∀ f h, a.mem 1 f → a.mem 1 h → a.mem 1 (fun i => add (f i) (h i))
  space : HasSize a.Small (q^(ℓ+1-g))
  kernel : ∀ b : I → Bool, 2*g+(a.ids.filter b).length ≤ ℓ →
    HasSize {f : a.Small // a.restriction b f = fun _ => zero}
      (q^(ℓ-(a.ids.filter b).length-g))

namespace RR
variable {a : Basis I W R L m ℓ D g} (r : RR a q)

theorem positive (h : HasSize (Bits W) q) : 0 < q := by
  obtain ⟨l,_,all,rfl⟩ := h
  exact List.length_pos_iff_exists_mem.mpr ⟨zero, all _⟩

private theorem add_cancel (x z : Bits W) : add (add x z) z = x := by
  funext i
  simp [add]

include r in
/-- 当点数受限时，任意一组值均由相同数量的小空间元素实现。 -/
theorem all_values (b : I → Bool) (hb : 2*g+(a.ids.filter b).length ≤ ℓ) :
    ∀ y, (∃ f, a.restriction b f = y) ∧
      HasSize {f : a.Small // a.restriction b f = y} (q^(ℓ-(a.ids.filter b).length-g)) := by
  let op := fun f h : a.Small =>
    (⟨fun i => add (f.val i) (h.val i), r.closed _ _ f.property h.property⟩ : a.Small)
  let Y := Fin ((a.ids.filter b).length + 1) → Bits W
  let plus := fun y z : Y => fun i => add (y i) (z i)
  let origin : Y := fun _ => zero
  have cancel (f z) : op (op f z) z = f :=
    Subtype.ext (funext fun i => add_cancel _ _)
  have diag (y) : plus y y = origin := by
    funext i w
    exact Bool.xor_self _
  have left (y) : plus origin y = y := by
    funext i w
    exact Bool.false_xor _
  have lin (f z) :
      a.restriction b (op f z) = plus (a.restriction b f) (a.restriction b z) := by
    funext i
    cases i using Fin.cases <;> rfl
  have sur := rr_surjective (a.restriction b) op plus origin cancel diag lin
    (positive r.field) hb r.space (r.kernel b hb) (r.field.vec _)
  exact fun y => ⟨sur y, fiber_size (a.restriction b) op plus origin
    cancel diag left lin (r.kernel b hb) y (sur y)⟩

include r in
theorem interpolation : a.Interpolation := by
  intro b hb v
  let target : Fin ((a.ids.filter b).length + 1) → Bits W :=
    Fin.cases (motive := fun _ => Bits W) zero (fun j => v ((a.ids.filter b).get j))
  obtain ⟨f,hf⟩ := (r.all_values b hb target).1
  refine ⟨f.val, f.property, congrFun hf 0, ?_⟩
  intro i hi
  obtain ⟨n,hn,hen⟩ := List.getElem_of_mem
    (List.mem_filter.mpr ⟨a.idsAll i, hi⟩)
  let j : Fin (a.ids.filter b).length := ⟨n,hn⟩
  have hget : (a.ids.filter b).get j = i := hen
  have eq := congrFun hf j.succ
  change f.val (some ((a.ids.filter b).get j)) = v ((a.ids.filter b).get j) at eq
  rw [hget] at eq
  exact eq

include r in
/-- 特化到本文的整数参数，允许公开任意不超过 m/(4D) 个地址。 -/
theorem rank (E : X → T → Bits W) (ts : List T) (full : ∀ t, t ∈ ts)
    {s e : Nat} (hD : 0 < D) (hs : 64*D ≤ s) (hm : m+1 = (s-1)*s^e)
    (hg : g ≤ s^e) (he : ℓ = Divisor.ell s e m D)
    (b : I → Bool) (hb : (a.ids.filter b).length ≤ m/(4*D)) :
    (a.masks E).Rank b := by
  apply a.rank E ts full r.interpolation b
  exact Nat.le_trans (parameters hD hs hm hg hb).2 (Nat.le_of_eq he.symm)

end RR
end DPF.AG
