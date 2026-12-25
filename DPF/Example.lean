import DPF.Tree

/-!
一个可直接实例化的分解族。把地址看作行列坐标，根函数是行和列判等比特的积。
分解后的任务是三个双线性函数之和，因此可沿任意布局继续分解。
这里没有用代数引理 A，不将这一实例的密钥长度当作主定理的次多项式界。
-/
namespace DPF

open Gate

variable {P U X I K : Type}

structure Bilinear (U X I K : Type) where
  row : U → Bits K
  col : U → Bits I
  pair : X → Bits I → Bits K → Bool
  left : ∀ x q r m, pair x (add q r) m = Bool.xor (pair x q m) (pair x r m)
  right : ∀ x q m n, pair x q (add m n) = Bool.xor (pair x q m) (pair x q n)

namespace Bilinear

variable (b : Bilinear U X I K)

def func (u : U) (x : X) := b.pair x (b.col u) (b.row u)

def param : Params U X I I K where
  mu := b.col
  eta := id
  coeff u _ := b.row u
  answer := b.pair
  linear := b.right

theorem branch_eq (u : U) (x : X) (q a : Bits I) :
    branch b.param u x q a = b.pair x q (b.row u) := by
  simp only [branch, param, id, b.left]
  generalize b.pair x a (b.row u) = y
  generalize b.pair x q (b.row u) = z
  cases y <;> cases z <;> rfl

def step : Step U X b.func where
  I := I
  J := I
  K := K
  par := b.param
  recover u r x := by
    refine Gate.correct b.param (fun x u => b.func u x)
      (fun u x q => b.pair x q (b.row u)) ?_ b.branch_eq u x r
    intro s y q
    simp only [q1, param, b.left, func]
    generalize b.pair y q (b.row s) = a
    generalize b.pair y (b.col s) (b.row s) = c
    cases a <;> cases c <;> rfl

def three {A : Type} (a b c : A) (i : Fin 3) :=
  if i.val = 0 then a else if i.val = 1 then b else c

def triplePair (x : X) (q : Bits (Fin 3 × I)) (m : Bits (Fin 3 × K)) :=
  (mix3 X).apply (fun i y => b.pair y (fun j => q (i,j)) (fun j => m (i,j))) x

def next : Bilinear (Key I K) X (Fin 3 × I) (Fin 3 × K) where
  row k z := three k.first.2 k.second.2 k.third.2 z.1 z.2
  col k z := three k.first.1 k.second.1 k.third.1 z.1 z.2
  pair := b.triplePair
  left x q r m := by
    let t (w : Bits (Fin 3 × I)) := fun i y =>
      b.pair y (fun j => w (i,j)) (fun j => m (i,j))
    have h : t (add q r) = fun i y => Bool.xor (t q i y) (t r i y) :=
      funext fun i => funext fun y => b.left y _ _ _
    change (mix3 X).apply (t (add q r)) x = _
    rw [h]
    exact (mix3 X).add (t q) (t r) x
  right x q m n := by
    let t (w : Bits (Fin 3 × K)) := fun i y =>
      b.pair y (fun j => q (i,j)) (fun j => w (i,j))
    have h : t (add m n) = fun i y => Bool.xor (t m i y) (t n i y) :=
      funext fun i => funext fun y => b.right y _ _ _
    change (mix3 X).apply (t (add m n)) x = _
    rw [h]
    exact (mix3 X).add (t m) (t n) x

theorem closure : b.next.func = b.step.child := rfl

def build {U I K : Type} (a : Bilinear U X I K) (t : Layout P) :
    Plan P X U a.func t :=
  match t with
  | .leaf p => .leaf p
  | .node c => .node a.step (fun i => build a.next (c i))

end Bilinear

/-- 输入、点和载荷均为任意值。 -/
def point [DecidableEq X] (s : X × Bool) (x : X) := s.2 && decide (s.1 = x)

variable (A D : Type) [DecidableEq A] [DecidableEq D]

def rectangle : Bilinear ((A × D) × Bool) (A × D) D A where
  row s a := s.2 && decide (s.1.1 = a)
  col s d := decide (s.1.2 = d)
  pair x q m := m x.1 && q x.2
  left x q r m := by cases h : m x.1 <;> simp [add]
  right x q m n := by cases h : q x.2 <;> simp [add]

theorem rectangle_point : (rectangle A D).func = point := by
  funext s x
  simp [Bilinear.func, rectangle, point, Prod.ext_iff, Bool.and_assoc]

def buildPoint (t : Layout P) : Plan P (A × D) ((A × D) × Bool) point t :=
  (rectangle_point A D) ▸ (rectangle A D).build t

namespace Five

abbrev Party := Fin 5
def all : List Party := [0,1,2,3,4]

open Bilinear (three)
open Layout (leaf node)

def arrangement : Layout Party :=
  node (three (leaf 0)
    (node (three (leaf 1) (leaf 2) (leaf 3)))
    (node (three (leaf 0)
      (node (three (leaf 1) (leaf 2) (leaf 4)))
      (node (three (leaf 1) (leaf 3) (leaf 4))))))

theorem covered : arrangement.covered all := by
  simp only [arrangement, Layout.covered]
  intro i
  have cases3 (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases3 i with rfl | rfl | rfl
  · rfl
  · intro j
    rcases cases3 j with rfl | rfl | rfl <;> rfl
  · intro j
    rcases cases3 j with rfl | rfl | rfl
    · rfl
    all_goals intro k; rcases cases3 k with rfl | rfl | rfl <;> rfl

theorem safe (B : Party → Bool) (h : (all.filter B).length ≤ 2) :
    arrangement.bad B = false := by
  change major (B 0) (major (B 1) (B 2) (B 3))
    (major (B 0) (major (B 1) (B 2) (B 4)) (major (B 1) (B 3) (B 4))) = false
  cases h0 : B 0 <;> cases h1 : B 1 <;> cases h2 : B 2 <;>
    cases h3 : B 3 <;> cases h4 : B 4 <;>
    simp [all, h0, h1, h2, h3, h4, major] at h ⊢

def scheme := (buildPoint A D arrangement).compile

theorem correctness : (scheme A D).Computes all point :=
  (buildPoint A D arrangement).correct all covered

theorem privacy (B : Party → Bool) (h : (all.filter B).length ≤ 2) :
    (scheme A D).Hides B :=
  (buildPoint A D arrangement).private_tree B (safe B h)

end Five
end DPF
