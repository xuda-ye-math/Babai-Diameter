import BabaiDiameter.Amplify.Seed

/-! The entire amplification fits in radius X to the ninth power. -/
set_option autoImplicit false
namespace BabaiDiameter.Amplify
open Module Submodule Vtlean.NonVN Natural Mixing
variable {H G K V : Type*} [Group H] [Group G] [Field K] [AddCommGroup V] [Module K V]

open OrbitSize Real

theorem budget {n : ℕ} {X : ℝ} (big : 10^12 ≤ (n:ℝ)) (size : (n:ℝ) ≤ X) :
    (Mixing.steps n:ℝ) ≤ X^9 ∧ n*(2*(Mixing.steps n:ℝ)+4) ≤ X^9 := by
  have pos : 1 ≤ (n:ℝ) := by linarith
  have ub := Mixing.length pos
  have nx : 1 ≤ X := pos.trans size
  have lo := one_le_pow₀ nx (n:=7)
  have k : (Mixing.steps n:ℝ) ≤ 33 * X^7 := ub.trans (by gcongr)
  have e : 2*(Mixing.steps n:ℝ)+4 ≤ X^8 := by
    rw [pow_succ]
    linarith only [k,lo,mul_le_mul_of_nonneg_left
      (show (70:ℝ) ≤ X by linarith) (by positivity : 0 ≤ X^7)]
  rw [pow_succ' _ 8]
  exact ⟨(show (Mixing.steps n:ℝ) ≤ X^8 by linarith).trans
    (le_mul_of_one_le_left (by positivity) nx),
    mul_le_mul size e (by positivity) (by linarith)⟩

variable [IsSimpleGroup G] [Fintype G] [Fintype K] [FiniteDimensional K V] {p : H →* G}
  {ρ : H →* (V ≃ₗ[K] V)} (a : DenseCover p ρ) (na : ¬ IsMulCommutative G)
  {B : BallSystem G} (gen : Subgroup.closure (B.sets 1 : Set G) = ⊤)
include a na gen

theorem middle {X : ℝ} (size : log (Fintype.card G) ≤ X) {x : G}
    (hx : x ∈ B.sets 1) (nx : x ≠ 1) (no : ¬ LargeClass x) :
    ∃ z : H, p z ∈ B.sets (X^9) ∧ LargeClass (p z) ∧ weight ρ z ≤ finrank K V/2^23 := by
  let : Finite V := finiteSpace K V
  have high := a.high
  obtain ⟨μ,short,s⟩ := walk a.onto a.irreducible (by linarith) gen
  obtain ⟨y,hy,pos,small⟩ := seed na gen a hx nx no
  obtain ⟨z,hz,lo,hi⟩ := amplify s (by linarith) short (by positivity)
    (by norm_num) hy pos small (by linarith)
  exact ⟨z,B.mono (budget high (a.degree.trans size)).2 hz,
    a.of_middle na lo.le (by linarith),by linarith⟩


end BabaiDiameter.Amplify
