import BabaiDiameter.Blocks.Partition
import BabaiDiameter.Lifts.Local

/-! Exact multiplication, dimensions and the first local quotient map. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {σ ρ : Equiv.Perm J} {A B C : Matrix I I ℂ} {τ δ : ℝ}
  {m n l : ℕ} {x y z : G}
open scoped commutatorElement
variable {L : Subgroup G} {d : G → I → ℂ} {i j : I} {k : ℕ}
variable {π : G → Equiv.Perm J}

namespace Action
variable (a : Action V s Y L M e π)
include a

theorem central (p : Within V s Y 90 x) (u : x ∈ Subgroup.centralizer (L : Set G)) :
    π x = 1 :=
  a.fixed x p (fun y b _ _ => Subgroup.mem_centralizer_iff.mp u y b)

theorem identity : π 1 = 1 := a.central (a.toChart.id _) (Subgroup.one_mem _)

theorem mul (p : Within V s Y 90 x) (q : Within V s Y 90 y)
    (r : Within V s Y 90 (x*y)) : π (x*y) = π x*π y := by
  have h := a.toChart
  have t := ((a.pattern x p).mul (a.pattern y q)
    (h.unit p (by decide)) (h.unit q (by decide))).close (h.approx p q (by decide) (by decide))
  exact ((a.pattern _ r).mono (tiny_le h.one (by decide : 85 ≤ 90))).unique (t.mono h.limit)
    a.onto (h.unit r (by decide)) (h.small (by decide))

theorem inv (p : Within V s Y 90 x) : π x⁻¹ = (π x)⁻¹ := by
  have e := a.mul (x:=x) (y:=x⁻¹) p (V.inv p) (by rw [mul_inv_cancel]; exact a.toChart.id _)
  rw [mul_inv_cancel,a.identity] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem dimensions [DecidableEq J] (p : Within V s Y 90 x) (b : J) :
    dim e (π x b) = dim e b :=
  (a.pattern _ p).dimension (a.toChart.unit p (by decide)) (a.toChart.small_square (by decide)) b

theorem exactOn {S : Finset G} (sub : S ⊆ V.sets s) : Lifts.Exact S (Y^40) π := by
  have h := a.toChart
  have y : 1 ≤ Y^40 := one_le_pow₀ h.one
  have t : Vtlean.NonVN.ball S (Y^40) ⊆ V.sets (s*Y^90) := by
    have b := V.words h.start (zero_le_one.trans y) sub
    rw [mul_comm] at b
    exact b.trans (V.mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide)) h.start))
  exact ⟨y,a.identity,fun _ p _ q r => a.mul (t p) (t q) (t r)⟩

end Action

end BabaiDiameter.Blocks
