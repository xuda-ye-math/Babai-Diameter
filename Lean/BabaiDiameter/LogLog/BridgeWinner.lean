import BabaiDiameter.LogLog.BridgeTolerance

/-! On the good set every maximizing label is close to the identity,
and all long constraints hold. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Orbit

variable {G : Type} [Group G] {d : ℕ} (s : Orbit G d) {z : E d} {g : G}

theorem noise_scale (hz : z ∈ s.good) : 100*√(s.ZNoise z) ≤ s.a*s.T := by
  apply le_trans _ s.scale
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hz) (by norm_num)

theorem far_inner (into : s.Cover) (hz : z ∈ s.good) (hg : g ∈ s.A s.L) (far : g ∉ s.A s.T) :
    ⟪z,s.b g⟫ < s.a * ‖s.b g‖^2 := by
  have gt : s.T < ‖s.b g‖ := lt_of_not_ge far
  have inc := s.mono (show s.L ≤ s.L+3*s.T by linarith only [s.Tp]) hg
  have b := s.noise_first into inc z
  apply ((le_abs_self _).trans b).trans_lt
  have a : ‖s.b g‖+4*s.ρ ≤ 2*‖s.b g‖ := by linarith only [s.tiny,gt]
  have m := mul_le_mul_of_nonneg_left a (show 0 ≤ 2*√(s.ZNoise z) by positivity)
  have n := mul_lt_mul_of_pos_left gt s.ap
  have l : 4*√(s.ZNoise z) < s.a * ‖s.b g‖ :=
    by linarith only [n,s.noise_scale hz,sqrt_nonneg (s.ZNoise z)]
  linarith only [m,mul_lt_mul_of_pos_right l (s.Tp.trans gt)]

theorem far_score (into : s.Cover) (hz : z ∈ s.good) (hg : g ∈ s.A s.L) (far : g ∉ s.A s.T) :
    s.score g z < 0 :=
  mul_neg_of_pos_of_neg (mul_pos (by norm_num) s.ap) (sub_neg.mpr (s.far_inner into hz hg far))

theorem extend_region (into : s.Cover) :
    s.region s.T ⊆ s.region s.L ∪ s.goodᶜ := by
  intro y ht
  by_cases good : y ∈ s.good
  · left
    intro k hk
    by_cases b : k ∈ s.A s.T
    · exact ht _ b
    · linarith only [s.far_inner into good hk b,mul_pos s.ap s.Λp]
  · exact Or.inr good

def Wins (q : G) (z : E d) : Prop :=
  q ∈ s.A s.T ∧ 0 ≤ s.score q z ∧ ∀ g ∈ s.A (3*s.T), s.score g z ≤ s.score q z

theorem winner [Fintype G] (into : s.Cover) (hz : z ∈ s.good) : ∃ q, s.Wins q z := by
  classical
  let F := Finset.univ.filter fun g => g ∈ s.A (3*s.T)
  have mem (g : G) : g ∈ F ↔ g ∈ s.A (3*s.T) := by simp [F]
  have one := (mem 1).mpr (s.one_mem (by linarith only [s.Tp]))
  obtain ⟨q,hq,w⟩ := Finset.exists_max_image F (fun g => s.score g z) ⟨1,one⟩
  have pos : 0 ≤ s.score q z := by simpa only [s.score_one] using w 1 one
  refine ⟨q,?_,pos,fun g hg => w g ((mem _).mpr hg)⟩
  by_contra far
  have ql := s.mono s.length ((mem _).mp hq)
  exact pos.not_gt (s.far_score into hz ql far)

end Orbit

end BabaiDiameter.LogLog.Bridge
