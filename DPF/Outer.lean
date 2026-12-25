import DPF.Linear
import DPF.Example

/-!
以坐标形式描述地址和编码。A 是地址位的编号，W 是一个域元素的位编号。
Bits R 是编码随机带。这里把编码和各树内层独立的随机带分开。
-/
namespace DPF
open Gate

variable {R I A W L P X U : Type}

structure Masks (U R I A : Type) where
  base : U → I → Bits A
  noise : I × A → Bits R → Bool
  linear : ∀ j, Linear.Additive (noise j)

namespace Masks
variable (c : Masks U R I A)

def enc (u : U) (r : Bits R) (i : I) : Bits A :=
  fun a => Bool.xor (c.base u i a) (c.noise (i,a) r)

def shift (w : Bits R) : Shuffle (Bits R) where
  fwd r := add r w
  bwd r := add r w
  left r := by funext i; simp [add]
  right r := by funext i; simp [add]

/-- 只要求所有可能泄露的地址位对应的随机系数行线性无关。 -/
def Rank (bad : I → Bool) : Prop :=
  ∃ js : List (I × A), (∀ i, bad i = true → ∀ a, (i,a) ∈ js) ∧ Linear.Independent c.noise js

theorem private_addresses (bad : I → Bool) (h : c.Rank bad) (u v : U) :
    ∃ e : Shuffle (Bits R), ∀ r i, bad i = true → c.enc v (e.fwd r) i = c.enc u r i := by
  obtain ⟨js, hjs, hp⟩ := h
  obtain ⟨w, hw⟩ := Linear.solve c.noise c.linear js hp
    (fun j => Bool.xor (c.base v j.1 j.2) (c.base u j.1 j.2))
  refine ⟨shift w, ?_⟩
  intro r i hi
  funext a
  simp only [enc, shift, c.linear (i,a) r w, hw (i,a) (hjs i hi a)]
  cases c.base v i a <;> cases c.base u i a <;> cases c.noise (i,a) r <;> rfl

end Masks

/-- 线性函数空间的一组基的比特坐标。inputs 是所有可观测坐标的列表。
    secret 给出原点处求值并投影到一比特的线性泛函。
    unique 只要求观测同时为零时，原点的这一位也为零。 -/
structure Space (I W L : Type) where
  inputs : List (I × W)
  row : I × W → Bits L → Bool
  secret : Bits L → Bool
  rowsLin : ∀ j, Linear.Additive (row j)
  secretLin : Linear.Additive secret
  unique : ∀ f, (∀ j ∈ inputs, row j f = false) → secret f = false

def Space.recovers (s : Space I W L) (js : List (I × W)) : Prop :=
  ∀ v, total js (fun j => s.row j v) = s.secret v

theorem Space.weights (s : Space I W L) : ∃ js, s.recovers js := by
  obtain ⟨js, _, e⟩ := Linear.recover s.row s.rowsLin s.inputs s.secret s.secretLin s.unique
  exact ⟨js, e⟩

def select [DecidableEq Y] (z : Y) : Y → Bool := fun y => decide (y = z)

theorem singleton_sum {Y : Type} [DecidableEq Y] (ys : List Y) (z : Y)
    (one : ys.count z = 1) (f : Y → Bool) :
    total ys (fun y => f y && select z y) = f z := by
  have e : total ys (fun y => if y = z then f z else false) = f z :=
    give_correct z (fun v (_ : Unit) => f v) ys one z () ()
  refine Eq.trans ?_ e
  apply congrArg (total ys)
  funext y
  by_cases h : y = z <;> simp [h, select]

/-- 选择那些在最终投影中系数为 1 的坐标。所有系数只需由公开编码计算一次。 -/
def decoder (ys : List (Bits A)) (test : X → Bits A → Bits W) (js : List (I × W)) :
    LinearMix I (Bits A) X where
  apply b x := total js (fun j => total ys (fun y => test x y j.2 && b j.1 y))
  zero x := by simp [total_zero]
  add f g x := by simp only [Bool.and_xor_distrib_left, total_add]

/-- 复合后的编码值属于可重构空间。Polynomial.lean 从乘积闭包证明这个条件。 -/
def Fits (c : Masks U R I A) (s : Space I W L) (test : X → Bits A → Bits W)
    (target : U → X → Bool) : Prop :=
  ∀ u r x, ∃ v, (∀ i w, test x (c.enc u r i) w = s.row (i,w) v) ∧
                    s.secret v = target u x

variable [DecidableEq (Bits A)]

theorem decoder_correct (c : Masks U R I A) (s : Space I W L)
    (ys : List (Bits A)) (once : ∀ y, ys.count y = 1)
    (test : X → Bits A → Bits W) (js : List (I × W)) (hj : s.recovers js)
    (target : U → X → Bool) (fit : Fits c s test target) (u : U) (r : Bits R) (x : X) :
    (decoder ys test js).apply (fun i => select (c.enc u r i)) x = target u x := by
  obtain ⟨v, e, es⟩ := fit u r x
  refine Eq.trans ?_ ((hj v).trans es)
  apply congrArg (total js)
  funext j
  exact (singleton_sum ys _ (once (c.enc u r j.1)) (fun y => test x y j.2)).trans (e _ _)

variable [DecidableEq P]

/-- 对给定的所有树一次性生成方案。重构下标独立于秘密和串谋集合。
    定理同时断言所有输入的正确性以及所有合格串谋的联合密钥隐私。 -/
theorem forest (c : Masks U R I A) (s : Space I W L)
    (ys : List (Bits A)) (once : ∀ y, ys.count y = 1)
    (ps : List P) (layout : I → Layout P)
    (trees : ∀ i, Plan P (Bits A) (Bits A) select (layout i))
    (owners : ∀ i, (layout i).covered ps)
    (test : X → Bits A → Bits W) (target : U → X → Bool) (fit : Fits c s test target)
    (t : Nat) (rank : ∀ B : P → Bool, (ps.filter B).length ≤ t →
      c.Rank (fun i => (layout i).bad B)) :
    ∃ js : List (I × W),
      let d := assemble c.enc (fun i => (trees i).compile) (decoder ys test js).apply
      d.Computes ps target ∧ ∀ B : P → Bool, (ps.filter B).length ≤ t → d.Hides B := by
  obtain ⟨js, hj⟩ := s.weights
  refine ⟨js, ?_, ?_⟩
  · exact assemble_computes c.enc (fun i => (trees i).compile) (decoder ys test js) ps
      target (fun _ => select) (fun i => (trees i).correct ps (owners i))
      (decoder_correct c s ys once test js hj target fit)
  · intro B h
    exact assemble_hides c.enc (fun i => (trees i).compile) (decoder ys test js).apply B
      (fun i => (layout i).bad B) (fun i => (trees i).private_tree B)
      (c.private_addresses _ (rank B h))

end DPF
