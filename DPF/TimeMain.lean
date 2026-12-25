import DPF.TimeLayout
import DPF.TimeTree
import DPF.RandomCost
import DPF.Online

/-!
# Polynomial online cost for the one-hot construction

The bound includes all bits of the generator's tape. No enumeration of
the large inner address domain is used by the online algorithms.
-/
namespace DPF.Time
open Gate Size

private theorem aggregate {S m w r : Nat} (hs : 4 ≤ S) (hm : m ≤ S^4)
    (hw : w ≤ S) (hr : r ≤ S^5) :
    w*(r+2)+r+m*w ≤ S^8 ∧ m*w+1 ≤ S^8 := by
  have h₁ : m*w ≤ S^5 := Nat.le_trans (Nat.mul_le_mul hm hw) (Nat.le_of_eq (Nat.pow_succ _ _).symm)
  have h₂ : w*(r+2) ≤ S^6+S*2 := by
    rw [Nat.pow_succ S 5,Nat.mul_comm w,Nat.add_mul,Nat.mul_comm 2]
    exact Nat.add_le_add (Nat.mul_le_mul hr hw) (Nat.mul_le_mul_right _ hw)
  have h₃ : S ≤ S^5 := by simpa using Nat.pow_le_pow_right (n:=S) (by omega) (show 1 ≤ 5 by decide)
  have h₄ : S^5 ≤ S^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₅ : S^6*16 ≤ S^8 := by
    rw [show 8=6+2 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)
  omega

theorem cap_pos (S : Nat) : 2 ≤ cap S :=
  Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ 2^(level S + 128 * (V S * V S)) from
    Nat.pow_pos (by decide))

private theorem work_bound {S h : Nat} (depth : h ≤ 7*V S)
    (small : (cap S)^(140*(V S+1)+10) ≤ S) :
    work (cap S) h (cap S) ≤ S := by
  have pos := cap_pos S
  have le : cap S + 1 ≤ cap S ^ 2 := by
    rw [Nat.pow_two]
    have := Nat.mul_le_mul_left (cap S) pos
    omega
  apply Nat.le_trans _ small
  apply Nat.le_trans (Nat.mul_le_mul_right _ le)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem cover {p : Nat} (t : DPF.Layout (Fin p)) : t.covered (List.finRange p) := by
  induction t with
  | leaf q => exact (List.nodup_finRange p).count_of_mem (List.mem_finRange q)
  | node _ ih => exact ih

/-- At the public scale S, a single fixed set of formulas handles all
secrets and public queries. Each output bit costs at most 2 S^8 visits. -/
theorem at_scale :
    ∃ S₀ : Nat, ∀ S, S₀ ≤ S → ∀ N p t : Nat, N+1 ≤ S → p ≤ S → 2*t < p →
      2*p ≤ (U S+1)^1*(p-2*t) → Online N p t ((cap S)^2) (S^8) := by
  obtain ⟨s₀, build⟩ := layout
  obtain ⟨s₁, bound⟩ := subpolynomial 140 10
  refine ⟨max 4 (max s₀ s₁),?_⟩
  intro S hs N p t hn hp ht gap
  obtain ⟨h,m,A,R,as,rs,enc,f,trees,facts,depth,hm,ha,hr,root,random,
    rank,correct,terms,fit,load⟩ := build S (by omega) N p t hn hp ht gap
  let b := as.map (fun i (y : Bits A) => y i)
  have sep : Separates b := by
    intro u v he
    exact funext fun i => he _ (List.mem_map.mpr ⟨i,ha i,rfl⟩)
  have first : Size.Bound b.length (start S) := by
    rw [Size.Bound,show b.length = as.length from List.length_map _]
    exact root
  have ready := fun i => tree (f := f i) b sep (terms i) (fit i)
    facts.levels facts.height first facts.price facts.width facts.budget (cap_pos S)
  let d := fun i => (ready i).choose
  let part := fun i => (d i).compile
  let ids := List.finRange m
  let cost := work (cap S) h (cap S)
  let len := fun i q => (trees i).load q * Price (V S) (start S) h
  have pc : ∀ i, Program (part i) (fun g => g ∈ b) (len i) cost cost :=
    fun i => Classical.choice (ready i).choose_spec
  have source : ∀ (_ : Fin m) (g : Bits A → Bool), g ∈ b →
      ∃ i : A, g = fun y => y i := by
    intro _ g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨i,rfl⟩
  have sh : ∀ (i : Fin m) g, g ∈ b →
      Cost ((Coins.raw rs hr).source (fun _ : Fin N × Bool → Bool => True)) (rs.length+2)
        (fun w => g (enc.enc w.1 w.2 i)) := by
    intro i g hg
    obtain ⟨a,rfl⟩ := source i g hg
    exact share_cost rs hr enc i a
  let s := assemble enc.enc part (parity ids (Fin N)).apply
  have all := parallel (B := fun _ => True) ids List.mem_finRange enc.enc
    (Coins.raw rs hr) (show 1 ≤ rs.length+2 by omega) (fun _ g => g ∈ b) sh part len pc
  have combined := aggregate (S := S) (by omega) hm (work_bound depth (bound S (by omega))) random
  have pl : Program s (fun _ => True) (fun _ => (cap S)^2) (S^8) (S^8) := by
    refine (Classical.choice all).weaken ?_ ?_ ?_
    · intro q
      unfold len
      rw [budget_scale,Nat.pow_two]
      exact Nat.mul_le_mul (load q) facts.price
    · simpa only [Coins.raw,ids,List.length_finRange] using combined.1
    · simpa only [ids,List.length_finRange] using combined.2
  refine online s pl ⟨pl.coin.uniform,?_,?_,fun q => ⟨pl.key q,pl.size q,pl.sep q⟩⟩
    (Nat.pow_pos (by omega))
  · exact assemble_computes enc.enc part (parity ids _) _ _ f
      (fun i => (d i).correct _ (cover _)) correct
  · intro B hb
    exact assemble_hides enc.enc part _ B (fun i => (trees i).bad B)
      (fun i => (d i).private_tree B) (enc.private_addresses _ (rank B hb))

end DPF.Time
