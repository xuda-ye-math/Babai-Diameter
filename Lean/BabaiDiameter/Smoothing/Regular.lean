import BabaiDiameter.Smoothing.Moment
import BabaiDiameter.Smoothing.Comparison

/-! A coupling between rotated increments and increments of conjugates. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
open scoped ComplexOrder
variable {G : Type*} [Group G] [Fintype G]

noncomputable def jump (v : G → ℝ) (g : G) := complexVector (increment v g)
noncomputable def jumpMoment (μ : Law G) (v : G → ℝ) := moment μ (jump v)

theorem jump_norm (v : G → ℝ) (g : G) : l2Norm (jump v g) = displacement v g :=
  complexVector_norm _

theorem jumpMoment_trace (μ : Law G) (v : G → ℝ) :
    (jumpMoment μ v).trace.re = stepEnergy μ v := by
  simp only [jumpMoment,moment_trace,jump_norm,stepEnergy]

theorem jumpMoment_pos (μ : Law G) (v : G → ℝ) : (jumpMoment μ v).PosSemidef :=
  moment_pos _ _

theorem conjugate_displacement (v : G → ℝ) (d y : G) :
    displacement v (d*y*d⁻¹) = displacement (rotateVector d⁻¹ v) y := by
  have eq : increment v (d*y*d⁻¹) = rotateVector d (increment (rotateVector d⁻¹ v) y) := by
    funext x
    simp [increment,rotateVector,mul_assoc]
  rw [← increment_norm,eq,rotate_norm,increment_norm]

noncomputable def conjugateLaw (δ μ : Law G) :=
  (δ.prod μ).map fun p => p.1*p.2*p.1⁻¹

omit [Fintype G] in
theorem conjugateLaw_dom {δ μ : Law G} {L : ℝ} (hd : ConjugationBound δ μ L) :
    Dominated (conjugateLaw δ μ) μ L := by
  have eq : conjugateLaw δ μ = δ.bind fun d => μ.map fun y => d*y*d⁻¹ := by
    exact Law.ext' fun _ => rfl
  rw [eq]
  exact hd.domination

theorem conjugate_energy {δ μ : Law G} {L : ℝ} (hd : ConjugationBound δ μ L) (v : G → ℝ) :
    (δ.ex fun d => stepEnergy μ (rotateVector d⁻¹ v)) ≤ L * stepEnergy μ v := by
  have le := hd (fun g => displacement v g ^ 2) (fun _ => sq_nonneg _)
  simp only [conjugate_displacement] at le
  exact le

variable [DecidableEq G]

theorem jumpMoment_norm (μ : Law G) (v : G → ℝ) :
    (jumpMoment μ v).frobeniusNorm ≤ stepEnergy μ v := by
  rw [← jumpMoment_trace]
  exact (frobeniusNorm_le_traceNorm _).trans_eq (jumpMoment_pos _ _).traceNorm_eq

theorem regular_rotate (d : G) (v : G → ℝ) :
    (regularAction G).rep d *ᵥ complexVector v = complexVector (rotateVector d v) := by
  rw [regularAction_apply,UnitaryRep.ofMulAction_mulVec]
  rfl

theorem rotated_jump_norm (v : G → ℝ) (d y : G) :
    l2Norm ((regularAction G).rep d *ᵥ jump v y - jump v (d*y*d⁻¹)) =
      displacement (increment v d⁻¹) y := by
  have eq : increment v (d*y*d⁻¹) - rotateVector d (increment v y) =
      rotateVector d (increment (increment v d⁻¹) y) := by
    funext x
    simp [increment,rotateVector,mul_assoc]
    ring
  rw [jump,regular_rotate,l2Norm_sub_comm,jump,
    show ∀ f g : G → ℝ, complexVector f - complexVector g = complexVector (f-g) by
      intros; funext x; simp [complexVector],
    eq,complexVector_norm,rotate_norm,increment_norm]

theorem rotated_moment_eq (δ μ : Law G) (v : G → ℝ) :
    (regularAction G).average δ (jumpMoment μ v) =
      moment (δ.prod μ) (fun p => (regularAction G).rep p.1 *ᵥ jump v p.2) := by
  apply hs_ext
  intro T
  rw [UnitaryAction.average_hs,moment,hs_matMean,Law.ex_prod]
  apply δ.ex_congr
  intro d
  rw [UnitaryAction.turn_dual,jumpMoment,moment,hs_matMean]
  exact μ.ex_congr fun y => by rw [← UnitaryAction.turn_dual,turn_outer]

theorem rotated_difference {δ μ : Law G} {L : ℝ} (hd : ConjugationBound δ μ L)
    (v : G → ℝ) :
    let A := (regularAction G).average δ (jumpMoment μ v)
    let B := jumpMoment (conjugateLaw δ μ) v
    (A-B).traceNorm ^ 2 ≤ (δ.ex fun d => stepEnergy μ (increment v d⁻¹)) *
      (2 * (stepEnergy μ v + L * stepEnergy μ v)) := by
  have le := (conjugateLaw_dom hd).ex (f:=fun x => displacement v x ^ 2) (fun x => sq_nonneg _)
  change stepEnergy (conjugateLaw δ μ) v ≤ L * stepEnergy μ v at le
  have nn := δ.ex_nonneg (fun d => stepEnergy μ (increment v d⁻¹))
    (fun _ => stepEnergy_nonneg _ _)
  dsimp only
  apply le_trans (b:=(δ.ex fun d => stepEnergy μ (increment v d⁻¹)) *
      (2 * (((regularAction G).average δ (jumpMoment μ v)).trace.re +
         (jumpMoment (conjugateLaw δ μ) v).trace.re)))
  · rw [rotated_moment_eq,show jumpMoment (conjugateLaw δ μ) v =
        moment (δ.prod μ) (fun p => jump v (p.1*p.2*p.1⁻¹)) from moment_map _ _ _]
    have eq := moment_change (δ.prod μ) (fun p => (regularAction G).rep p.1 *ᵥ jump v p.2)
      (fun p => jump v (p.1*p.2*p.1⁻¹))
    simp only [Law.ex_prod,rotated_jump_norm] at eq
    exact eq
  rw [UnitaryAction.average_trace,jumpMoment_trace,jumpMoment_trace]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_right le _) (by norm_num)) nn

end BabaiDiameter
