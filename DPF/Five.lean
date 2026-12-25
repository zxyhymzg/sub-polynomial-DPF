import DPF.Compiler

namespace DPF

/-- 本文的二进制 DPF 定义。ps 是公开参与方列表。 -/
def IsDPF {X P : Type} [DecidableEq X] (ps : List P) (t bits : Nat)
    (d : Scheme P (X × Bool) X) : Prop :=
  Uniform d.Coins ∧ d.Computes ps point ∧
  (∀ B : P → Bool, (ps.filter B).length ≤ t → d.Hides B) ∧
  ∀ p, Pack (d.Key p) bits

def Scheme.pull {U U' P X : Type} (d : Scheme P U X) (a : U' → U) : Scheme P U' X :=
  { d with gen := fun u => d.gen (a u) }

namespace Five
open Size

def code {N : Nat} : Option (Fin N) → Nat
  | none => N
  | some x => x.val

theorem below {N : Nat} (x : Option (Fin N)) : code x ≤ N := by
  cases x <;> simp [code] <;> omega

theorem code_inj {N : Nat} (x y : Option (Fin N)) (e : code x = code y) : x = y := by
  cases x <;> cases y <;> simp [code] at * <;> omega

def digits (N : Nat) : Digits (Option (Fin N)) (Fin N) Nat Bool where
  order := List.range (N.log2+1)
  alphabet := [false, true]
  complete := by intro m; cases m <;> simp
  val s i := (code s).testBit i
  test x i := x.val.testBit i
  injective u v h := by
    apply code_inj
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases e : i < N.log2 + 1
    · exact h i (List.mem_range.mpr e)
    · have hi : N < 2^i :=
        Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (below u) hi),
          Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (below v) hi)]

theorem equal_point (N : Nat) (s : Fin N × Bool) (x : Fin N) :
    (digits N).equal (address s) x = point s x := by
  rw [← address_correct]
  apply Bool.eq_iff_iff.mpr
  rw [Digits.equal, List.all_eq_true, decide_eq_true_iff]
  constructor
  · intro h
    exact (digits N).injective _ _ (fun j hj => of_decide_eq_true (h j hj))
  · intro e j _
    rw [e]
    change decide (x.val.testBit j = x.val.testBit j) = true
    simp

theorem depth : arrangement.fitsDepth 3 := by
  have cases3 (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  intro i
  rcases cases3 i with rfl | rfl | rfl
  · trivial
  · intro j
    rcases cases3 j with rfl | rfl | rfl <;> trivial
  · intro j
    rcases cases3 j with rfl | rfl | rfl
    · trivial
    all_goals intro k; rcases cases3 k with rfl | rfl | rfl <;> trivial

theorem load_le (p : Party) : arrangement.load p ≤ 3 := by
  change Fin 5 at p
  have h : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

def limit (N : Nat) := 2^(2^(15 * V N + 54))

/-- 无需假设外层编码、抽样器或分解参数存在。结论包含两种载荷。 -/
theorem short (N : Nat) :
    ∃ d : Scheme Party (Fin N × Bool) (Fin N), IsDPF all 2 (limit N) d := by
  let j := U N + 6
  let v := V N + 2
  have w : (digits N).order.length ≤ Shift.width j := by
    change (List.range (N.log2+1)).length ≤ _
    rw [List.length_range]
    have h : N.log2 < 2^(U N + 1) := Nat.lt_log2_self
    have e := shift_width j
    unfold j at e
    rw [show U N + 6 + 1 = U N + 1 + 6 by omega, Nat.pow_add 2 (U N+1) 6] at e
    unfold j
    omega
  have a : (digits N).alphabet.length ≤ 2^(j^3) :=
    Nat.pow_le_pow_right (n := 2) (by decide)
        (show 1 ≤ j^3 from Nat.pow_pos (by unfold j; omega))
  have hv : j+1 ≤ 2^v := by
    have he : U N < 2^((U N).log2+1) := Nat.lt_log2_self
    unfold v V j
    rw [show (U N).log2 + 2 + 2 = (U N).log2 + 1 + 3 by omega, Nat.pow_add 2 _ 3]
    omega
  obtain ⟨d, uniform, lengths⟩ :=
    digitsPlan (digits N) arrangement depth w a (by unfold j; omega) hv
  refine ⟨d.compile.pull address,uniform,?_,?_,?_⟩
  · intro u r x
    exact (d.correct all covered (address u) r x).trans (equal_point N u x)
  · intro B h u v
    exact d.private_tree B (safe B h) (address u) (address v)
  · intro p
    apply (lengths p).more
    have hn := load_le p
    let z := 15 * V N + 52
    have e : Price v (3*v+1) 3 = 2^(2^z) := by
      unfold Price; congr 2; unfold v z; omega
    rw [e]
    calc
      _ ≤ 2^2 * 2^(2^z) := Nat.mul_le_mul_right _ (by omega)
      _ = 2^(2+2^z) := (Nat.pow_add _ _ _).symm
      _ ≤ _ := by
        unfold limit
        apply Nat.pow_le_pow_right (by decide)
        rw [show 15 * V N + 54 = z + 2 by unfold z; omega, Nat.pow_add 2 z 2]
        have hp : 1 ≤ 2^z := Nat.pow_pos (by decide)
        omega

/-- 极限的量词顺序。固定任意次根，所有充分大的 N 同时满足所需界。 -/
theorem subpolynomial (n : Nat) :
    ∃ N₀, ∀ N : Nat, N₀ ≤ N →
      ∃ d : Scheme Party (Fin N × Bool) (Fin N), IsDPF all 2 (limit N) d ∧
        (limit N)^n ≤ N := by
  obtain ⟨N₀,h⟩ := envelope_subpoly 69 n
  refine ⟨N₀, ?_⟩
  intro N hN
  obtain ⟨d,hd⟩ := short N
  refine ⟨d, hd, Nat.le_trans (Nat.pow_le_pow_left ?_ _) (h N hN)⟩
  unfold limit
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.pow_le_pow_right (by decide)
  have hp : 1 ≤ V N := by unfold V; omega
  have hq : V N ≤ V N * V N := by simpa using Nat.mul_le_mul_left (V N) hp
  omega

end Five
end DPF
