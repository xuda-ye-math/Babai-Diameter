import BabaiDiameter.Models.Separation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A volume bound for separated local images in the operator norm unit ball.
The ambient space of complex matrices has real dimension twice the number of entries. -/
set_option autoImplicit false
namespace BabaiDiameter
open MeasureTheory Metric Module Real
open scoped ENNReal

theorem bounded_packing {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (D : Finset I) (u : I → E)
    {a : ℝ} (ap : 0 < a) {m : ℕ} (fit : 1+a ≤ 2^m*a)
    (small : ∀ x ∈ D, ‖u x‖ ≤ 1)
    (apart : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → a+a ≤ ‖u x - u y‖) :
    D.card ≤ 2^(m * finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have dis : Set.PairwiseDisjoint (D : Set I) (fun i => ball (u i) a) := by
    intro i hi j hj h
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    exact apart i hi j hj h
  have cover : (⋃ i ∈ D, ball (u i) a) ⊆ ball (0:E) (2^m*a) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_zero_right,add_comm]
    exact le_trans (add_le_add_left (small i hi) a) fit
  have vol := measure_mono (μ:=μ) cover
  rw [measure_biUnion_finset dis (fun _ _ => measurableSet_ball),
    μ.addHaar_ball_mul_of_pos 0 (by positivity : (0:ℝ) < 2^m)] at vol
  simp only [μ.addHaar_ball_center,Finset.sum_const,nsmul_eq_mul] at vol
  have b := (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ ap).ne'
    measure_ball_lt_top.ne).mp vol
  have c := ENNReal.toReal_le_of_le_ofReal (by positivity) b
  rw [pow_mul]
  exact_mod_cast c

open Matrix
open scoped Matrix.Norms.L2Operator
variable {G : Type*} [Group G] {Ω D : Finset G} {d : ℕ} {M : G → Matrix (Fin d) (Fin d) ℂ}
  {ε : ℝ}

theorem LocalModel.pair_separated (h : LocalModel Ω ε M) (sep : Separated Ω (1/20000) M)
    (accurate : ε ≤ 1/100000) {x y : G} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (ne : x ≠ y) (hd : x⁻¹*y ∈ Ω) : 1/100000 ≤ (M x - M y).opNorm := by
  have h1 := sep _ hd (mt inv_mul_eq_one.mp ne) 1 norm_one
  rw [one_smul] at h1
  have h2 := h.diff_approx hx hy hd
  have h3 := opNorm_sub_le_add_sub (M (x⁻¹*y)) ((M x)ᴴ * M y) 1
  rw [opNorm_sub_comm (M (x⁻¹*y)) ((M x)ᴴ * M y)] at h3
  have eq : ((M x)ᴴ * M y - 1).opNorm = (M x - M y).opNorm := by
    rw [← opNorm_unitary_mul (h.unitary x hx),Matrix.mul_sub,← Matrix.mul_assoc,
      show M x * (M x)ᴴ = 1 from mem_unitaryGroup_iff.mp (h.unitary x hx),
      Matrix.one_mul,Matrix.mul_one,opNorm_sub_comm]
  rw [eq] at h3
  linarith only [h1,h2,h3,accurate]

theorem LocalModel.capacity (h : LocalModel Ω ε M) (sep : Separated Ω (1/20000) M)
    (accurate : ε ≤ 1/100000) (sub : D ⊆ Ω)
    (diff : ∀ x ∈ D, ∀ y ∈ D, x⁻¹*y ∈ Ω) :
    D.card ≤ 2^(36*d^2) := by
  have pack := bounded_packing D M (by norm_num : (0:ℝ) < 1/200000)
    (m:=18) (by norm_num)
    (fun x hx => by rw [← opNorm_eq_norm]; exact h.norm_le (sub hx))
    (fun x hx y hy ne => by
      rw [← opNorm_eq_norm]
      linarith only [h.pair_separated sep accurate (sub hx) (sub hy) ne (diff x hx y hy)])
  rw [Module.finrank_matrix,Complex.finrank_real_complex,Fintype.card_fin] at pack
  exact pack.trans_eq (by congr 1; ring)

end BabaiDiameter
