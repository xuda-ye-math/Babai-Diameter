import BabaiDiameter.Sections.Witness
import BabaiDiameter.Sections.Perfect

/-! The short central extension for the factors left after the two local actions. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]
variable {P : Type*} [Group P] {q : G →* P} {W : Subgroup G}
  {V : BallSystem G} {s r X Y : ℝ}

theorem safe_radius (sn : 0 ≤ s) (large : 16 ≤ Y) :
    3*(s*Y^20*Y^3) ≤ s*Y^30 := by
  have yn : 0 ≤ Y := by linarith
  have h : 3 ≤ Y^7 :=
    (show 3 ≤ Y by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ s*Y^23 by positivity)]

theorem remainder [Finite G] [Finite P] {D : Subgroup G} [D.Normal] {T S : Set G}
    {A : Subgroup P} [Group.IsPerfect A] (sn : 0 ≤ s) (large : 16 ≤ Y) (le : X ≤ Y)
    (small : log (Nat.card G) ≤ X) (size : log (Nat.card P) ≤ X)
    (gen : Subgroup.closure T = D)
    (capture : ∀ x ∈ V.sets (s*Y^30), x ∈ q.ker → x ∈ centralizer (D : Set G) → x ∈ D)
    (lift : ∀ a ∈ A, ∃ x ∈ V.sets (s*Y^20), x ∈ S ∧ q x = a)
    (inside : ∀ x ∈ S, ∀ c ∈ T, ⁅x,c⁆ ∈ D ⊓ centralizer (D : Set G))
    (comm : ∀ x ∈ S, ∀ y ∈ S, ∀ c ∈ T, x*⁅y,c⁆ = ⁅y,c⁆*x) :
    ∃ M : Subgroup G, M ≤ centralizer (D : Set G) ∧ Cover V q A (s*Y^26) M := by
  have h := witness gen lift inside comm
  have k := (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr A.card_le_card_group)).trans size
  have yn : 0 ≤ Y := by linarith
  rw [show s*Y^26 = s*Y^20*Y^6 by ring]
  apply h.cover (by positivity) k small large le
  intro x hx m e
  have d := capture x (V.mono (safe_radius sn large) hx) (MonoidHom.mem_ker.mpr e) m
  exact mem_centralizer_iff.mpr fun y hy => (mem_centralizer_iff.mp hy x d).symm

end BabaiDiameter.Sections
