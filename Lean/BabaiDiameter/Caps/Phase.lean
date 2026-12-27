import BabaiDiameter.Caps.Two
import BabaiDiameter.Foundations.States

/-! Selecting one complex phase for a large subfamily of the cap. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {η : ℝ} {α I : Type*}

structure PhaseNet (η : ℝ) (D : Finset ℂ) : Prop where
  unit : ∀ z ∈ D, ‖z‖ = 1
  cover : ∀ a : ℂ, a ≠ 0 → ∃ z ∈ D, (1-η)*‖a‖ ≤ (z*a).re

theorem phase_net (hp : 0 < η) : ∃ D : Finset ℂ, PhaseNet η D := by
  classical
  obtain ⟨T,sub,finite,cover⟩ := (isCompact_sphere (0:ℂ) 1).finite_cover_balls hp
  refine ⟨finite.toFinset,?_,?_⟩
  · intro z hz
    simpa only [Metric.mem_sphere,dist_zero_right] using sub (finite.mem_toFinset.mp hz)
  · intro a ha
    let w := (‖a‖:ℂ)/a
    have hw : ‖w‖ = 1 := by
      rw [show w = (‖a‖:ℂ)/a by rfl,norm_div,Complex.norm_real,norm_norm,
        div_self (norm_ne_zero_iff.mpr ha)]
    have mem : w ∈ Metric.sphere (0:ℂ) 1 := by rwa [Metric.mem_sphere,dist_zero_right]
    obtain ⟨z,hz,h⟩ := Set.mem_iUnion₂.mp (cover mem)
    rw [Metric.mem_ball,dist_eq_norm] at h
    refine ⟨z,finite.mem_toFinset.mpr hz,?_⟩
    have l := Complex.re_le_norm ((w-z)*a)
    rw [norm_mul,sub_mul,Complex.sub_re,show w*a=(‖a‖:ℂ) by
      unfold w; rw [div_mul_cancel₀ _ ha],Complex.ofReal_re] at l
    linarith only [l,mul_le_mul_of_nonneg_right h.le (norm_nonneg a)]

namespace PhaseNet
variable {D : Finset ℂ} (h : PhaseNet η D)
include h

theorem nonempty : D.Nonempty := by
  obtain ⟨z,hz,-⟩ := h.cover 1 one_ne_zero
  exact ⟨z,hz⟩

theorem select (μ : Law α) (f : α → ℂ) {b : ℝ} (bp : 0 ≤ b) (hs : η ≤ 1) :
    ∃ z ∈ D, μ.pr (fun i => b < ‖f i‖^2) ≤
      D.card * μ.pr (fun i => (1-η)*√b ≤ (z*f i).re) := by
  let Q := fun z : ℂ => fun i => (1-η)*√b ≤ (z*f i).re
  obtain ⟨z,hz,hi⟩ := D.exists_max_image (fun z => μ.pr (Q z)) h.nonempty
  refine ⟨z,hz,le_trans (μ.pr_mono ?_) (μ.pr_exists_mem_le_card_mul D (E:=Q) hi)⟩
  intro i h1
  have ne : f i ≠ 0 := by
    intro eq
    rw [eq,norm_zero] at h1
    linarith only [h1,bp]
  obtain ⟨a,ha,le⟩ := h.cover _ ne
  have ll := sqrt_le_sqrt h1.le
  rw [sqrt_sq (norm_nonneg _)] at ll
  exact ⟨a,ha,(mul_le_mul_of_nonneg_left ll (sub_nonneg.mpr hs)).trans le⟩

end PhaseNet

variable [Fintype I]

theorem ip_sumVec (μ : Law α) (v : α → I → ℂ) (w : I → ℂ) :
    ip w (sumVec μ v (fun _ => 1)) = cx μ (fun i => ip w (v i)) := by
  simp only [ip,dot_sumVec,one_mul]

theorem mean_projection (μ : Law α) (v : α → I → ℂ) {w : I → ℂ} (hw : l2Norm w = 1)
    {z : ℂ} (hz : ‖z‖ = 1) {a : ℝ}
    (le : ∀ i ∈ μ.support, a ≤ (z*ip w (v i)).re) :
    a ≤ l2Norm (sumVec μ v (fun _ => 1)) := by
  have p := μ.const_le_ex_support le
  rw [← cx_re μ (fun i => z*ip w (v i)),cx_left,← ip_sumVec] at p
  have u := p.trans (Complex.re_le_norm _)
  rw [norm_mul,hz,one_mul] at u
  exact u.trans ((ip_norm _ _).trans_eq (by rw [hw,one_mul]))

end BabaiDiameter.Moments
