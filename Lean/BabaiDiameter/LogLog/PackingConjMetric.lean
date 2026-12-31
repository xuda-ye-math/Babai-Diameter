import BabaiDiameter.LogLog.PackingConjCoupling

/-! The phase metric, and how a near translation detects a phase. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real Finset Quantum
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace Conj

variable {G I J : Type} {k d M T : ℝ}

variable [Fintype G] (μ : Law G) (x y z v : G → ℂ)

theorem phase_sq : phaseDistance μ x y ^ 2 = μ.ex (fun g => ‖x g-y g‖^2) :=
  Real.sq_sqrt (μ.ex_nonneg _ (fun _ => sq_nonneg _))

theorem phase_nn : 0 ≤ phaseDistance μ x y := Real.sqrt_nonneg _

theorem phase_self : phaseDistance μ x x = 0 := by
  simp only [phaseDistance,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Law.ex_const,sqrt_zero]

theorem phase_symm : phaseDistance μ x y = phaseDistance μ y x := by
  unfold phaseDistance
  congr 1
  exact μ.ex_congr (fun _ => by rw [norm_sub_rev])

private def vector (x : G → ℂ) := fun g => (Real.sqrt (μ.mass g):ℂ) * x g

theorem phase_norm : phaseDistance μ x y = l2Norm (vector μ x - vector μ y) := by
  rw [← Real.sqrt_sq (l2Norm_nonneg _),l2Norm_sq,phaseDistance,Law.ex_eq_sum_mass]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  simp only [Pi.sub_apply,vector,← mul_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (μ.mass_nonneg _)]

theorem phase_tri : phaseDistance μ x z ≤ phaseDistance μ x y + phaseDistance μ y z := by
  rw [phase_norm,phase_norm,phase_norm,← sub_add_sub_cancel (vector μ x) (vector μ y) (vector μ z)]
  exact l2Norm_add_le _ _

theorem phase_four :
    phaseDistance μ x v ≤ phaseDistance μ x y + phaseDistance μ y z + phaseDistance μ z v :=
  (phase_tri μ x z v).trans (add_le_add_left (phase_tri μ x y z) _)

theorem phase_diam (hx : ∀ g ∈ μ.support, ‖x g‖ = 1) (hy : ∀ g ∈ μ.support, ‖y g‖ = 1) :
    phaseDistance μ x y ≤ 2 := by
  refine Real.sqrt_le_iff.mpr ⟨by norm_num,μ.ex_le_const_support (fun g hg => ?_)⟩
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) _
  rw [hx g hg,hy g hg]
  norm_num

theorem phase_congr (hx : ∀ g ∈ μ.support, x g = z g) (hy : ∀ g ∈ μ.support, y g = v g) :
    phaseDistance μ x y = phaseDistance μ z v := by
  unfold phaseDistance
  congr 1
  exact μ.ex_congr_support (fun g hg => by rw [hx g hg,hy g hg])

theorem phase_test {a b : ℂ} (hx : ∀ g ∈ μ.support, ‖x g‖ = 1) (hb : ‖b‖ = 1)
    (hz : ∀ g ∈ μ.support, z g = a*x g) (hv : ∀ g ∈ μ.support, v g = b*y g) :
    ‖a-b‖ ≤ phaseDistance μ z v + phaseDistance μ x y := by
  let u := fun g => b*x g
  have e : phaseDistance μ z u = ‖a-b‖ := by
    unfold phaseDistance
    rw [μ.ex_congr_support (ψ := fun _ => ‖a-b‖^2) (fun g hg => by
      dsimp only [u]
      rw [hz g hg,← sub_mul,norm_mul,hx g hg,mul_one]),Law.ex_const,Real.sqrt_sq (norm_nonneg _)]
  have t : phaseDistance μ v u = phaseDistance μ x y := by
    rw [phase_symm μ v]
    unfold phaseDistance
    congr 1
    refine μ.ex_congr_support (fun g hg => ?_)
    dsimp only [u]
    rw [hv g hg,← mul_sub,norm_mul,hb,one_mul]
  rw [← e,← t]
  exact phase_tri μ z v u

theorem discard {p : Law I} {e : I → ℝ} {r : ℝ} (pos : 0 < r)
    (small : p.ex (fun i => e i^2) ≤ r^3) :
    p.pr (fun i => ¬ (0 < p.mass i ∧ e i ≤ r)) ≤ r := by
  refine le_trans (p.pr_mono_support (F := fun i => r^2 < e i^2) ?_) ?_
  · intro i hi bad
    have h : r < e i := lt_of_not_ge (fun l => bad ⟨Law.mass_pos hi,l⟩)
    exact pow_lt_pow_left₀ h pos.le (by decide)
  refine (p.pr_gt_le (fun _ => sq_nonneg _) (pow_pos pos _)).trans ?_
  rw [div_le_iff₀ (pow_pos pos _),← pow_succ']
  exact small

end Conj
end BabaiDiameter.LogLog.Packing
