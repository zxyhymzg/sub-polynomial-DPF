import DPF.Size
import DPF.ShiftCount

/-!
# 外层网格的显式整数参数

a 为字母表大小，d 为位数。d = ceil((⌊log₂ S⌋+1)/U)，其中
U = ⌊log₂ ⌊log₂ S⌋⌋。s 取严格大于 64D 的最小二次幂。
输入和隐藏地址均从 0 开始编号，none 占据编号 N。
-/
namespace DPF.DigitBounds
open DPF.Size

def a (S : Nat) := 2^(U S)
def d (S : Nat) := (S.log2 + U S) / U S
def D (S : Nat) := d S * a S
def s (S : Nat) := 2^((64*D S).log2 + 1)
def q (S : Nat) := s S ^ 2
def r (S : Nat) := (q S).log2

variable {S N : Nat}

theorem large {u : Nat} (h : 2^(2^u) ≤ S) : u ≤ U S := by
  have hp : 0 < 2^(2^u) := Nat.pow_pos (by decide)
  have h₁ : 2^u ≤ S.log2 := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le hp h))).mpr h
  have hp' : 0 < 2^u := Nat.pow_pos (by decide)
  exact (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le hp' h₁))).mpr h₁

theorem digit_product (hu : 12 ≤ U S) :
    S.log2 < U S * d S ∧ U S * d S ≤ 3*a S := by
  have hm := Nat.mod_lt (S.log2+U S) (show 0 < U S by omega)
  have he := Nat.mod_add_div (S.log2+U S) (U S)
  have ht : S.log2 < 2^(U S + 1) := Nat.lt_log2_self
  have hs : U S < 2^(U S) := Nat.lt_two_pow_self
  rw [Nat.pow_succ] at ht
  unfold d a
  omega

theorem capacity (hu : 12 ≤ U S) : S < (a S)^(d S) := by
  have h : S < 2^(S.log2+1) := Nat.lt_log2_self
  unfold a
  rw [← Nat.pow_mul]
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (digit_product hu).1)

def digits (k : Nat) (hk : 0 < k) : ∀ n : Nat, Nat → Fin n → Fin k
  | 0, _, i => nomatch i
  | n+1, v, i => Fin.cases (motive := fun _ => Fin k)
      ⟨v%k,Nat.mod_lt v hk⟩ (digits k hk n (v/k)) i

theorem digits_inj (k : Nat) (hk : 0 < k) (n x y : Nat)
    (hx : x < k^n) (hy : y < k^n)
    (he : digits k hk n x = digits k hk n y) : x = y := by
  induction n generalizing x y with
  | zero => simp at hx hy; omega
  | succ n ih =>
    have hm : x%k = y%k := congrArg Fin.val (congrFun he 0)
    have hq : x/k = y/k := by
      refine ih _ _ ((Nat.div_lt_iff_lt_mul hk).mpr ?_) ((Nat.div_lt_iff_lt_mul hk).mpr ?_) ?_
      · rwa [← Nat.pow_succ]
      · rwa [← Nat.pow_succ]
      · exact funext fun i => congrFun he i.succ
    calc
      x = x%k + k*(x/k) := (Nat.mod_add_div x k).symm
      _ = y%k + k*(y/k) := by rw [hm,hq]
      _ = y := Nat.mod_add_div y k

def number : Option (Fin N) → Nat
  | none => N
  | some i => i.val

theorem number_inj (x y : Option (Fin N)) (e : number x = number y) : x = y := by
  cases x <;> cases y <;> simp only [number] at e
  · rfl
  · omega
  · omega
  · exact congrArg some (Fin.ext e)

/-- 显式的 d 位 a 进制编码，包括隐藏全零函数的额外位置。 -/
def address (S : Nat) (u : Option (Fin N)) : Fin (d S) → Fin (a S) :=
  digits (a S) (Nat.pow_pos (by decide)) (d S) (number u)

theorem address_inj (hu : 12 ≤ U S) (hn : N+1 ≤ S)
    (u v : Option (Fin N)) (e : address S u = address S v) : u = v := by
  have short (z : Option (Fin N)) : number z < (a S)^(d S) := by
    apply Nat.lt_trans _ (capacity hu)
    cases z <;> simp only [number] <;> omega
  exact number_inj _ _ (digits_inj _ _ _ _ _ (short u) (short v) e)

theorem encode (hu : 12 ≤ U S) (hn : N+1 ≤ S) :
    ∃ repr : Option (Fin N) → Fin (d S) → Fin (a S),
      ∀ u v, repr u = repr v → u = v :=
  ⟨address S, address_inj hu hn⟩

theorem height (hu : 12 ≤ U S) : U S + 11 ≤ 2^(V S) := by
  have hi : U S < 2^((U S).log2 + 1) := Nat.lt_log2_self
  unfold V
  rw [Nat.pow_succ]
  omega

theorem degree (hu : 12 ≤ U S) :
    0 < D S ∧ a S ≤ D S ∧ D S ≤ 2^(2*U S+2) := by
  obtain ⟨hl,hh⟩ := digit_product hu
  have ha : 0 < a S := Nat.pow_pos (by decide)
  have hd : 0 < d S := by
    apply Nat.pos_of_ne_zero
    intro dz
    rw [dz, Nat.mul_zero] at hl
    omega
  have h : d S ≤ 4*a S := by
    have le := Nat.le_mul_of_pos_left (d S) (show 0 < U S by omega)
    omega
  refine ⟨Nat.mul_pos hd ha, Nat.le_mul_of_pos_left _ hd, ?_⟩
  calc
    D S ≤ 4*a S * a S := Nat.mul_le_mul_right _ h
    _ = 2^(2*U S+2) := by
      unfold a
      rw [Nat.two_mul, Nat.pow_add _ _ 2, Nat.pow_add]
      change (2:Nat)^2 * _ * _ = _ * 2^2
      ac_rfl

theorem field_size (hu : 12 ≤ U S) :
    64*D S ≤ s S ∧ s S ≤ 128*D S ∧ q S = 2^(r S) ∧ r S ≤ 6 * U S := by
  obtain ⟨hD, _, hd⟩ := degree hu
  have nz : 64*D S ≠ 0 := by omega
  have lo : 64*D S < s S := Nat.lt_log2_self
  have hi : s S ≤ 128*D S := by
    have h := Nat.log2_self_le nz
    unfold s
    rw [Nat.pow_succ]
    omega
  have he : q S = 2^(r S) := by
    unfold r q s
    rw [← Nat.pow_mul, Nat.log2_two_pow]
  refine ⟨Nat.le_of_lt lo, hi, he, ?_⟩
  have hs : s S ≤ 2^(2*U S+2+7) := by rw [Nat.pow_add _ _ 7]; omega
  have exp : 2^(r S) ≤ 2^(6*U S) := by
    rw [← he]
    calc
      q S ≤ (2^(2*U S+2+7))^2 := Nat.pow_le_pow_left hs _
      _ ≤ 2^(6*U S) := by
        rw [← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_of_not_lt (fun bad => (Nat.not_lt_of_ge exp) (Nat.pow_lt_pow_right (by decide) bad))

theorem bounds (hu : 12 ≤ U S) :
    0 < D S ∧ D S ≤ 2^(2*2^(V S)) ∧ 64*D S ≤ s S ∧ s S ≤ 128*D S ∧
    q S = 2^(r S) ∧ d S*r S ≤ Shift.width (U S + 10) ∧
    U S + 11 ≤ 2^(V S) ∧ a S ≤ q S := by
  obtain ⟨hd,had,he⟩ := degree hu
  obtain ⟨lo,hi,eq,hr⟩ := field_size hu
  have hh := height hu
  refine ⟨hd, Nat.le_trans he (Nat.pow_le_pow_right (by decide) (by omega)), lo, hi,
    eq, ?_, hh, Nat.le_trans (show a S ≤ s S by omega) (Nat.le_self_pow (by decide) _)⟩
  have h := (digit_product hu).2
  have w := Shift.width_pow (U S + 10)
  rw [Nat.pow_add _ (U S+10) 1, Nat.pow_add _ (U S) 10] at w
  have m := Nat.mul_le_mul_left (d S) hr
  rw [Nat.mul_left_comm, Nat.mul_comm (d S) (U S)] at m
  unfold a at h
  omega

end DPF.DigitBounds
