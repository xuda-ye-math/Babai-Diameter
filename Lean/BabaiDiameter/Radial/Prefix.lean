import BabaiDiameter.Radial.Orthogonal
import BabaiDiameter.Smoothing.Moment
import BabaiDiameter.Smoothing.Resolvent
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The geometric average dominates every prefix up to its mean scale. -/
set_option autoImplicit false
namespace BabaiDiameter.Radial
open Matrix Real Finset
variable {l : ℝ} {n : ℕ}

theorem weight_lower (hl : 1 < l) (hn : (n:ℝ)+1 ≤ l) :
    1 ≤ 3*l*lengthWeight l n := by
  have lp := zero_lt_one.trans hl
  have sp := survival_pos hl
  have ll := log_le_sub_one_of_pos (inv_pos.mpr sp)
  rw [log_inv,show (survival l)⁻¹ = l/(l-1) by
    rw [survival,show 1-1/l=(l-1)/l by field_simp,inv_div]] at ll
  have le : -1 ≤ log (survival l ^ n) := by
    rw [log_pow]
    have up : l/(l-1)-1 = 1/(l-1) := by field_simp; ring
    rw [up] at ll
    have h : (n:ℝ)*(1/(l-1)) ≤ 1 := by
      rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
      linarith
    linarith only [h,mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg n)]
  have h := exp_le_exp.mpr le
  rw [exp_neg,exp_log (by positivity)] at h
  have lb : (3:ℝ)⁻¹ ≤ survival l^n := (inv_le_inv₀ (by norm_num) (exp_pos _)).mpr
    exp_one_lt_three.le |>.trans h
  rw [lengthWeight,← mul_assoc,show 3*l*(1/l)=3 by field_simp]
  linarith only [lb]

variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]

theorem prefix_le (μ : Law G) (hl : 1 < l) (hn : (n:ℝ) ≤ l)
    {f : G → ℝ} (nn : ∀ g, 0 ≤ f g) :
    ∑ j ∈ range n, (steps μ j).ex f ≤ 3*l*(geometric μ hl).ex f := by
  have h := ex_geometric μ hl f
  have p (j : ℕ) := (steps μ j).ex_nonneg f nn
  have up := h.summable.sum_le_tsum (range n)
    (fun j _ => mul_nonneg (lengthWeight_nonneg hl j) (p j))
  rw [h.tsum_eq] at up
  apply le_trans _ (mul_le_mul_of_nonneg_left up (by linarith))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have tj : (j:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (mem_range.mp hj)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (p j) (weight_lower hl (tj.trans hn))

omit [DecidableEq I] in
theorem outer_test (P : Matrix I I ℂ) (w : I → ℂ) :
    hs (outer w) (Pᴴ * P) = l2Norm (P *ᵥ w)^2 := by
  rw [hs_comm,hs,conjTranspose_mul,conjTranspose_conjTranspose,outer,mul_vecMulVec,
    trace_vecMulVec,dotProduct_comm,l2Norm_mulVec_sq]
  rfl

theorem moment_test (μ : Law G) (U : UnitaryAction G I) (b : G → I → ℂ)
    (P : Matrix I I ℂ) (g : G) :
    hs (U.turn g (moment μ b)) (Pᴴ*P) = energy μ (fun a => P *ᵥ U.rep g *ᵥ b a) := by
  rw [U.turn_dual,moment,hs_matMean]
  exact μ.ex_congr fun x => by rw [← U.turn_dual,turn_outer,outer_test]

theorem prefix_test (μ : Law G) (U : UnitaryAction G I) (b c : G → I → ℂ)
    (hc : mean μ c = 0)
    (dom : ∀ A : Matrix I I ℂ, energy μ (fun a => A *ᵥ c a) ≤ energy μ (fun a => A *ᵥ b a))
    (P : Matrix I I ℂ) (hl : 1 < l) (hn : (n:ℝ) ≤ l) :
    energy (sample μ n) (fun x => P *ᵥ mart id U c x) ≤
      3*l*hs (U.resolvent μ hl (moment μ b)) (Pᴴ*P) := by
  rw [mart_projection U μ hc,UnitaryAction.resolvent,U.average_hs]
  simp only [moment_test]
  refine le_trans ?_ (prefix_le μ hl hn (fun g => energy_nonneg μ (fun a => P *ᵥ U.rep g *ᵥ b a)))
  refine sum_le_sum fun j _ => (steps μ j).ex_mono fun g => ?_
  simpa only [mulVec_mulVec] using dom (P * U.rep g)

end BabaiDiameter.Radial
