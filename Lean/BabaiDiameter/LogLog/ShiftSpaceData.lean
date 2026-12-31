import BabaiDiameter.LogLog.ShiftSpaceLift
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! A block of small character values indexed by pairs of words. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.ShiftSpace
open Real

variable {M I : Type} [AddCommGroup M] [DecidableEq I]

abbrev len (u : FreeGroup I) := u.toWord.length

theorem len_mul (u v : FreeGroup I) : len (u * v) ≤ len u + len v := by
  simpa only [List.length_append] using (FreeGroup.toWord_mul_sublist u v).length_le

theorem len_one : len (1 : FreeGroup I) = 0 := by rw [len, FreeGroup.toWord_one]; rfl

theorem len_inv (u : FreeGroup I) : len u⁻¹ = len u := by
  rw [len, FreeGroup.toWord_inv, FreeGroup.invRev_length]

theorem len_mk (l : List (I × Bool)) : len (FreeGroup.mk l) ≤ l.length :=
  FreeGroup.norm_mk_le

structure Input (M I : Type) [AddCommGroup M] [DecidableEq I] where
  Z : ℕ
  ρ : ℝ
  P : Set (M →+ Torus)
  X₀ : Set M
  a : FreeGroup I → M →+ M
  act : ∀ x u v, a (u * v) x = a v (a u x)
  one : ∀ x, a 1 x = x
  comm : ∀ u v x, a u (a v x) = a v (a u x)
  size : log (Nat.card M) ≤ (Z : ℝ)
  large : 100 ≤ Z
  pos : 0 < ρ
  bound : ρ ≤ (Z : ℝ)⁻¹ ^ 8
  gen : AddSubgroup.closure X₀ = ⊤
  sep : ∀ y, (∀ χ ∈ P, χ y = 0) → y = 0
  small : ∀ x ∈ X₀, ∀ χ ∈ P, ∀ u, len u ≤ Z ^ 80 → ‖χ (a u x)‖ ≤ ρ

namespace Input
variable (d : Input M I)

def radius (n : ℕ) : ℕ := 2 * d.Z + n * (4 * d.Z ^ 77)

theorem next (n : ℕ) : d.radius (n + 1) = d.radius n + 4 * d.Z ^ 77 := by
  rw [radius, radius, add_mul, one_mul, add_assoc]

theorem room (n : ℕ) : d.radius n + 2 ≤ d.radius (n + 1) := by
  rw [d.next]
  have p := Nat.one_le_pow 77 d.Z (by have := d.large; omega)
  omega

theorem fits {n : ℕ} (hn : n ≤ 2 * d.Z + 1) : 2 * d.radius n ≤ d.Z ^ 80 := by
  have h := d.large
  have p := Nat.one_le_pow 77 d.Z (by omega)
  have c : 28 * d.Z ≤ d.Z ^ 3 := calc
    28 * d.Z ≤ d.Z ^ 2 * d.Z :=
      Nat.mul_le_mul_right _ ((by decide : 28 ≤ 100 ^ 2).trans (Nat.pow_le_pow_left h _))
    _ = d.Z ^ 3 := (pow_succ _ _).symm
  unfold radius
  calc
    _ ≤ 28 * d.Z * d.Z ^ 77 := by
      have t := Nat.mul_le_mul_right (4 * d.Z ^ 77) (show n ≤ 3 * d.Z by omega)
      nlinarith [Nat.mul_le_mul_left d.Z p]
    _ ≤ d.Z ^ 3 * d.Z ^ 77 := Nat.mul_le_mul_right _ c
    _ = _ := (pow_add d.Z 3 77).symm

theorem total_small : 2 * (d.Z : ℝ) * d.ρ < 1 / 2 := by
  have h : 100 ≤ (d.Z : ℝ) := by exact_mod_cast d.large
  have p : 0 < (d.Z : ℝ) := by linarith
  apply (mul_le_mul_of_nonneg_left d.bound (by positivity : 0 ≤ 2 * (d.Z : ℝ))).trans_lt
  rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  have t := pow_le_pow_right₀ (by linarith : 1 ≤ (d.Z : ℝ)) (by decide : 2 ≤ 8)
  nlinarith

theorem tiny : d.ρ < 1 / 2 := by
  have h : 100 ≤ (d.Z : ℝ) := by exact_mod_cast d.large
  exact (le_mul_of_one_le_left d.pos.le (by linarith : 1 ≤ 2 * (d.Z : ℝ))).trans_lt d.total_small

abbrev Row := d.X₀ × FreeGroup I
abbrev Col := d.P × FreeGroup I

def point (x : d.Row) := d.a x.2 x.1.val

variable [Finite M]

noncomputable def read (y : M) (c : d.Col) := lift c.1.val (d.a c.2 y)
noncomputable def entry (x : d.Row) (c : d.Col) := d.read (d.point x) c

theorem eval (x : d.Row) (c : d.Col) :
    d.entry x c = lift c.1.val (d.a (x.2 * c.2) x.1.val) := by
  rw [d.act]
  rfl

theorem entry_small (x : d.Row) (c : d.Col) (h : len x.2 + len c.2 ≤ d.Z ^ 80) :
    |(d.entry x c : ℝ)| ≤ d.ρ := by
  rw [d.eval, lift_abs]
  exact d.small _ x.1.property _ c.1.property _ ((len_mul _ _).trans h)

end Input
end BabaiDiameter.LogLog.ShiftSpace
