import BabaiDiameter.LogLog.BridgeRotated

/-! Counting the full translated sample at every good observation and
then integrating. The maximizing label need not be measurable. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Orbit
variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Orbit G d)

theorem count_good (into : s.Cover) {z : E d} (hz : z ∈ s.good) :
    (s.S.card:ℝ) * exp (-2*s.a^2*s.Λ) ≤ ∑ k ∈ s.D, s.piece k z := by
  obtain ⟨q,w⟩ := s.winner into hz
  let e := (Equiv.mulLeft q).toEmbedding
  have incl : s.S.map e ⊆ s.D := by
    intro k hk
    obtain ⟨h,hh,rfl⟩ := Finset.mem_map.mp hk
    exact s.neighbor_mem into w hh
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => s.piece_nonneg _ _))
  rw [Finset.sum_map]
  have b := Finset.sum_le_sum (s:=s.S) (fun h hh =>
    s.piece_lower (s.neighbor_region into hz w hh) (s.neighbor_score_lower into hz w hh))
  simp only [Finset.sum_const,nsmul_eq_mul] at b
  exact b

theorem count_average (into : s.Cover) :
    (s.S.card:ℝ) * exp (-2*s.a^2*s.Λ) * (stdGaussian (E d)).real s.good ≤
      s.D.card * (stdGaussian (E d)).real (s.region s.T) := by
  let r := (s.S.card:ℝ) * exp (-2*s.a^2*s.Λ)
  have i := (integrable_const (μ:=stdGaussian (E d)) r).indicator s.good_measurable
  have j := integrable_finsetSum s.D (fun k _ => s.piece_integrable k)
  have m (z : E d) : s.good.indicator (fun _ => r) z ≤ ∑ k ∈ s.D, s.piece k z := by
    by_cases hz : z ∈ s.good
    · rw [indicator_of_mem hz]
      exact s.count_good into hz
    · rw [indicator_of_notMem hz]
      exact Finset.sum_nonneg fun _ _ => s.piece_nonneg _ _
  have b := integral_mono i j m
  rw [integral_indicator s.good_measurable,setIntegral_const,smul_eq_mul,
    integral_finsetSum _ (fun k _ => s.piece_integrable k)] at b
  rw [mul_comm _ r] at b
  simp only [s.piece_integral,Finset.sum_const,nsmul_eq_mul] at b
  exact b

theorem mass_T (into : s.Cover) :
    exp (-s.J - 2*s.a^2*s.Λ) * (1-exp (-s.J*s.R/2)) ≤
      (stdGaussian (E d)).real (s.region s.T) := by
  have a := s.count_average into
  rw [s.card_eq into,mul_assoc (s.S.card:ℝ),mul_assoc (s.S.card:ℝ),
    mul_le_mul_iff_right₀ s.pos] at a
  have b := s.Z_tail into
  rw [measureReal_compl s.good_measurable,probReal_univ] at b
  apply (mul_le_mul_iff_right₀ (exp_pos s.J)).mp
  rw [← mul_assoc,← exp_add,show s.J+(-s.J-2*s.a^2*s.Λ) = -2*s.a^2*s.Λ by ring]
  exact (mul_le_mul_of_nonneg_left (by linarith only [b]) (exp_nonneg _)).trans a

theorem mass_L (into : s.Cover) :
    exp (-s.J - 2*s.a^2*s.Λ) * (1-exp (-s.J*s.R/2)) - exp (-s.J*s.R/2) ≤
      (stdGaussian (E d)).real (s.region s.L) := by
  have m := ((s.mass_T into).trans (measureReal_mono (s.extend_region into))).trans
    (measureReal_union_le _ _)
  linarith only [m,s.Z_tail into]

end Orbit

end BabaiDiameter.LogLog.Bridge
