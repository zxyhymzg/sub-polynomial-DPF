import DPF.Five
import DPF.Asymptotic
import DPF.ShiftCount
import DPF.TermCount

/-!
从布局、采样轮次及编码的具体代数条件推出整个 DPF 性质。
这里没有假设内层 DPF 存在，也没有假设最终密钥长度和隐私。
本文件的定理以输入数据为条件，不能单独用来断言 AG 塔的存在。
-/
namespace DPF.General
open Gate Size

def cost (v h : Nat) := 2^(2^(3*v + 11 + h*(4*v+7)))

theorem account {v h m p n : Nat} (l : Size.Layout v h p m)
    (hn : n ≤ capacity l.n₀ p m l.R h) :
    n * Price v (3*v+1) h ≤ cost v h := by
  let e := 3*v + 10 + h*(4*v+7)
  have h₁ : n ≤ 2^(2^e) := Nat.le_trans (Nat.le_trans hn l.capacity_exp)
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by unfold e; omega)))
  have h₂ : Price v (3*v+1) h ≤ 2^(2^e) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by unfold e; omega))
  apply Nat.le_trans (Nat.mul_le_mul h₁ h₂)
  rw [← Nat.pow_add, ← Nat.mul_two, ← Nat.pow_succ, show e.succ =
    3*v + 11 + h*(4*v+7) by unfold e; omega]
  exact Nat.le_refl _

theorem cost_le {v h c : Nat} (hv : 1 ≤ v) (hh : h ≤ c*v) :
    cost v h ≤ 2^(2^((14+11*c)*(v*v))) := by
  have h₀ : v ≤ v*v := by simpa using Nat.mul_le_mul_left v hv
  have h₁ : h*(4*v+7) ≤ 11*c*(v*v) := by
    calc
      _ ≤ c*v*(11*v) := Nat.mul_le_mul hh (by omega)
      _ = _ := by ac_rfl
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul 14 (11*c)]
  omega

/-- S 至少为 max(N+1,p,16)。I 是树的位置，A 是内层地址位。
    外层编码空间与各个因子单独列在最下方。
    B 的标记依赖布局，不依赖目标和随机带。 -/
structure Setup (X P I A R L W D : Type) [DecidableEq P] [DecidableEq X]
    [DecidableEq (Bits A)] (S C t h : Nat) where
  ps : List P
  distinct : ps.Nodup
  parties : ∀ p, p ∈ ps
  ids : List I
  allIds : ∀ i, i ∈ ids
  layout : I → DPF.Layout P
  depth : ∀ i, (layout i).fitsDepth h
  limits : Size.Layout (V S) h ps.length ids.length
  load : ∀ p, budget ids (fun i => (layout i).load p) ≤
    capacity limits.n₀ ps.length ids.length limits.R h
  γ : Rat
  x₀ : Rat
  stop : Asymptotic.Choice S C h ps.length t limits.D γ x₀
  degreePos : 0 < limits.D
  over : 2*(ps.length:Rat) ≤ γ*limits.n₀
  sampling : ∀ B : P → Bool, (ps.filter B).length ≤ t →
    ∃ (μ : Nat → Rat) (e : Rat) (b : Nat),
      (∃ b₀ : Nat, b₀ ≤ t * ceilRatio limits.n₀ ps.length ∧ (b₀:Rat) = limits.n₀ * μ 0) ∧
      (∀ i, i < h → Nonempty (Sampler.Round (μ i) (μ (i+1)) e)) ∧
      0 < e ∧ e*(256*(limits.D:Rat)*2^h) ≤ 1 ∧
      (b:Rat) = listLen limits.n₀ limits.R h * μ h ∧
      (ids.filter (fun i => (layout i).bad B)).length ≤
        ceilRatio ids.length (listLen limits.n₀ limits.R h) * b
  j : Nat
  levels : 2*h ≤ j
  jpos : 1 ≤ j
  height : j+1 ≤ 2^(V S)
  coords : List A
  coordsAll : ∀ a, a ∈ coords
  width : coords.length ≤ Shift.width j
  ys : List (Bits A)
  once : ∀ y, ys.count y = 1
  random : List R
  masksAll : ∀ r, r ∈ random
  enc : Masks (X × Bool) R I A
  rank : ∀ b : I → Bool, (ids.filter b).length ≤ ids.length / (4 * limits.D) → enc.Rank b
  space : Space I W L
  product : ProductSpace space limits.D
  factors : Factors enc product D X
  matchesPoint : ∀ u x, (factors.positions x).all (factors.agrees u x) = point u x

variable {X P I A R L W D : Type} [DecidableEq P] [DecidableEq X] [DecidableEq (Bits A)]
    {S C t h : Nat}

theorem setup_rank (z : Setup X P I A R L W D S C t h)
    (B : P → Bool) (hb : (z.ps.filter B).length ≤ t) :
    z.enc.Rank (fun i => (z.layout i).bad B) := by
  obtain ⟨μ,e,b,hi,steps,he,small,hf,truncate⟩ := z.sampling B hb
  apply z.rank
  exact Asymptotic.bad_share z.limits z.stop z.over hi
    (fun i hi => Classical.choice (steps i hi)) he z.degreePos small hf truncate

theorem from_setup (z : Setup X P I A R L W D S C t h) :
    ∃ d : Scheme P (X × Bool) X, IsDPF z.ps t (cost (V S) h) d := by
  have cover : ∀ p, z.ps.count p = 1 :=
    fun p => z.distinct.count_of_mem (z.parties p)
  have owners : ∀ t : DPF.Layout P, t.covered z.ps := by
    intro t
    induction t with
    | leaf p => exact cover p
    | node _ ih => exact ih
  have trees := fun i => selectPlan z.coords z.coordsAll (z.layout i)
    (z.depth i) z.width z.levels z.jpos z.height
  let d := fun i => (trees i).choose
  obtain ⟨js, correct, priv⟩ := forest z.enc z.space z.ys z.once z.ps z.layout
    d (fun _ => owners _) z.factors.test point (z.factors.fits _ z.matchesPoint) t (setup_rank z)
  refine ⟨assemble z.enc.enc (fun i => (d i).compile) (decoder z.ys z.factors.test js).apply,
    ?_,correct,priv,?_⟩
  · exact (Uniform.bits z.random z.masksAll).pair
      (Uniform.bundle (T := fun i => (d i).compile.Coins)
        z.ids z.allIds (fun i => (trees i).choose_spec.1))
  · intro p
    have hpack := Pack.combine (T := fun i => (d i).compile.Key p)
      z.ids z.allIds (fun i => (z.layout i).load p * Price (V S) (3*V S+1) h)
      (fun i => (trees i).choose_spec.2 p)
    rw [budget_scale] at hpack
    exact hpack.more (account z.limits (z.load p))

theorem short (hs : 4 ≤ S) (z : Setup X P I A R L W D S C t h) :
    ∃ d : Scheme P (X × Bool) X,
      IsDPF z.ps t (2^(2^((14+11*(3*C+4))*(V S*V S)))) d := by
  obtain ⟨d,u,c,p,l⟩ := from_setup z
  exact ⟨d,u,c,p,fun r => (l r).more
    (cost_le (by unfold V; omega) (z.stop.depth hs z.limits.degree))⟩

theorem subpolynomial (C n : Nat) :
    ∃ S₀ : Nat, ∀ S, S₀ ≤ S →
    ∀ {X P I A R L W D : Type} [DecidableEq P] [DecidableEq X] [DecidableEq (Bits A)]
      {t h : Nat} (z : Setup X P I A R L W D S C t h),
      ∃ (b : Nat) (d : Scheme P (X × Bool) X), IsDPF z.ps t b d ∧ b^n ≤ S := by
  obtain ⟨S₀,h⟩ := envelope_subpoly (14+11*(3*C+4)) n
  refine ⟨max 4 S₀, ?_⟩
  intro S hs X P I A R L W D instP instX instA t h' z
  obtain ⟨d,hd⟩ := short (Nat.le_trans (Nat.le_max_left _ _) hs) z
  exact ⟨_,d,hd,h S (Nat.le_trans (Nat.le_max_right _ _) hs)⟩

end DPF.General
