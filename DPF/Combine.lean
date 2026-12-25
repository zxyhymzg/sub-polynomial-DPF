import DPF.Grid
import DPF.Placement
import DPF.RandomTree

namespace DPF.AG
open Gate Size

private theorem uniqueList {Y : Type} [DecidableEq Y] (l : List Y) :
    ∃ ys : List Y, ys.Nodup ∧ ∀ y ∈ l, y ∈ ys := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,nd,full⟩ := ih
    by_cases h : x ∈ ys
    · refine ⟨ys,nd,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | e
      · exact h
      · exact full y e
    · refine ⟨x :: ys,List.nodup_cons.mpr ⟨h,nd⟩,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | e
      · simp
      · exact List.mem_cons_of_mem _ (full _ e)

theorem enumerate {A : Type} [DecidableEq (Bits A)] (as : List A) (full : ∀ i, i ∈ as) :
    ∃ ys : List (Bits A), ∀ y, ys.count y = 1 := by
  classical
  obtain ⟨ys,hn,hy⟩ := uniqueList (Enumeration.labellings as)
  refine ⟨ys,?_⟩
  intro y
  obtain ⟨z,hz,e⟩ := Enumeration.labellings_all as y
  have h : z = y := funext fun i => e i (full i)
  exact hn.count_of_mem (h ▸ hy z hz)

variable {I W R L X T M K P : Type} [Lean.Grind.Field K] [DecidableEq P]
    [DecidableEq X] [DecidableEq M] {S C h t m g ℓ j : Nat}
    {γ x ε : Rat}

/-- Common compiler for both evaluation codes. The two inputs are the
degree bound for reconstruction and full rank on every small set. -/
theorem from_grid (ps : List P) (nd : ps.Nodup) (all : ∀ p, p ∈ ps)
    (limits : Size.Layout (V S) h ps.length m)
    (stop : Asymptotic.Choice S C h ps.length t limits.D γ x)
    (over : 2*(ps.length:Rat) ≤ γ*limits.n₀)
    (src : Placement.Inputs limits ε)
    (pos : 0 < limits.D)
    (a : Basis I W R L m ℓ limits.D g) (ids : a.ids.Nodup)
    (z : Grid a X T M K) (bd : limits.D*ℓ < m)
    (sm : ∀ b : I → Bool, (a.ids.filter b).length ≤ m/(4*limits.D) → z.enc.Rank b)
    (random : List R) (hr : ∀ r, r ∈ random)
    (levels : 2*h ≤ j) (jpos : 1 ≤ j) (height : j+1 ≤ 2^(V S))
    (width : (pairs z.digits a.bits).length ≤ Shift.width j) :
    ∃ d : Scheme P (X × Bool) X, IsDPF ps t (General.cost (V S) h) d := by
  classical
  have hfull : ∀ j : T × W, j ∈ pairs z.digits a.bits :=
    fun j => in_pairs (z.digitsFull j.1) (a.bitsAll j.2)
  obtain ⟨ys,once⟩ := enumerate _ hfull
  have equal := a.num
  suffices ∀ m' (lim : Size.Layout (V S) h ps.length m'), m' = a.ids.length →
       Asymptotic.Choice S C h ps.length t lim.D γ x →
       2*(ps.length:Rat) ≤ γ*lim.n₀ → Placement.Inputs lim ε →
       lim.D = limits.D → ∃ d : Scheme P (X × Bool) X, IsDPF ps t (General.cost (V S) h) d
       from this m limits equal.symm stop over src rfl
  intro m' lim hlen stop' over' src' hd
  subst m'
  obtain ⟨layout,depth,load,sampling⟩ := Placement.place nd all ids src' t
  have data : ∃ prod : ProductSpace (a.space bd) lim.D,
      ∃ f : Factors z.enc prod (T × M) X,
        ∀ u x, (f.positions x).all (f.agrees u x) = point u x := by
    rw [hd]
    exact ⟨_, z.factors bd, z.matchesPoint bd⟩
  obtain ⟨sp,factors,matchAt⟩ := data
  let schemeInput : General.Setup X P I (T × W) (T × R) L W (T × M) S C t h := {
    ps := ps
    distinct := nd
    parties := all
    ids := a.ids
    allIds := a.idsAll
    layout := layout
    depth := depth
    limits := lim
    load := load
    γ := γ
    x₀ := x
    stop := stop'
    degreePos := hd.symm ▸ pos
    over := over'
    sampling := sampling
    j := j
    levels := levels
    jpos := jpos
    height := height
    coords := pairs z.digits a.bits
    coordsAll := hfull
    width := width
    ys := ys
    once := once
    random := pairs z.digits random
    masksAll := fun r => in_pairs (z.digitsFull r.1) (hr r.2)
    enc := z.enc
    rank := fun b hb => sm b (by rwa [hd,equal] at hb)
    space := a.space bd
    product := sp
    factors := factors
    matchesPoint := matchAt }
  exact General.from_setup schemeInput

end DPF.AG
