import BabaiDiameter.Transfer.Path

/-! Transfer of the real part of the trace from the initial state to the
two endpoint laws. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real
variable {k X : ℝ}

namespace Regime
variable (reg : Regime k X)
include reg

theorem cutError_tiny : cutError k X ^ 2 ≤ 1 / radiusScale k X ^ 7 := by
  have q := reg.scale_two
  have qp : 1 ≤ radiusScale k X := by linarith
  have xp := reg.positive
  rw [cutError_eq]
  field_simp
  exact (reg.dominates_fixed (m:=20) (by norm_num)).trans (le_self_pow₀ qp (by decide))

theorem transfer_room :
    X^9 * (pathBudget k X * (10 * cutError k X ^ 2 * (1 / radiusScale k X ^ 7))) ≤
      (1 / radiusScale k X)^2 := by
  have qp := reg.scale_two
  have xp := reg.positive
  rw [cutError_eq,pathBudget,walkScale_eq]
  field_simp
  have le : 10 * X^41 ≤ radiusScale k X := by
    apply le_trans _ (reg.dominates_fixed (m:=42) (by norm_num))
    rw [pow_succ X 41,mul_comm 10]
    exact mul_le_mul_of_nonneg_left (by linarith [reg.large]) (by positivity)
  linarith only [le]

end Regime

namespace CutData
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsSimpleGroup G]
  {R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} {s : h.Selected i j m} (c : CutData s l)

noncomputable def test := (regularAction G).traceTest c.E (h.witness i)
noncomputable def envelope (g : G) := 8 * cutError k X ^ 2 * c.angle g ^ 2 + 2 * cutError k X ^ 4

theorem envelope_pos (g : G) : 0 ≤ c.envelope g := by unfold envelope; positivity

theorem test_step (g y : G) (hy : y ∈ A) :
    (c.test (y*g) - c.test g)^2 ≤ c.envelope g := by
  let U := regularAction G
  have an : 0 ≤ c.angle g := U.angle_nonneg _ _ _
  have en := U.speed_nonneg c.E y
  have le : |c.test (y*g) - c.test g| ≤ 2 * cutError k X * c.angle g + cutError k X ^ 2 := by
    apply (U.trace_step c.projection (h.witness i) g y).trans
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (c.letter_speed hy) (by norm_num)) an)
      (pow_le_pow_left₀ en (c.letter_speed hy) _)
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) le 2).trans
  unfold envelope
  linarith only [sq_nonneg (2 * cutError k X * c.angle g - cutError k X ^ 2)]

theorem small_envelope {ρ : Law G} (le : (ρ.ex fun g => c.angle g ^ 2) ≤ 1/radiusScale k X ^ 7) :
    ρ.ex c.envelope ≤ 10 * cutError k X ^ 2 * (1/radiusScale k X ^ 7) := by
  unfold envelope
  simp only [Law.ex_add,Law.ex_const_mul,Law.ex_const]
  linarith only [mul_le_mul_of_nonneg_left le (sq_nonneg (cutError k X)),
    mul_le_mul_of_nonneg_left h.critical.regime.cutError_tiny (sq_nonneg (cutError k X))]

theorem transfer {τ : Law G} (T : Tilt h.letters τ (2*walkScale k X) (pathCap X j))
    (ang : ((h.visits (s.cap.le.trans (Nat.le_succ _)) T).ex fun g => c.angle g ^ 2) ≤
      1 / radiusScale k X ^ 7) :
    |τ.ex c.test - c.test 1| ≤ 1 / radiusScale k X := by
  have reg := h.critical.regime
  have xp := reg.positive
  have qp := h.critical.radius_exceeds
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply (h.visits_transfer (s.cap.le.trans (Nat.le_succ _)) T c.test c.envelope
    c.test_step c.envelope_pos).trans
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (c.small_envelope ang) reg.pathBudget_pos.le)
    (by positivity : 0 ≤ X^9)).trans reg.transfer_room

theorem endpoint :
    |s.principal.ex c.test - c.test 1| ≤ 1 / radiusScale k X ∧
    |s.translated.ex c.test - c.test 1| ≤ 1 / radiusScale k X :=
  ⟨c.transfer s.primary_path c.path_angle.1,c.transfer s.translated_path c.path_angle.2⟩

end CutData
end BabaiDiameter
