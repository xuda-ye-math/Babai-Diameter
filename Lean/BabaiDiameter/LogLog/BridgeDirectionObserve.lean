import BabaiDiameter.LogLog.BridgeDirectionCompare

/-! A random derivative estimate uniform in the selected observation points. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Frame
variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d) {σ ε t : ℝ}

theorem derivative_average (into : s.orbit.Cover) (adm : s.Admissible σ ε t)
    (A : E d →L[ℝ] E d) (op : ‖A‖ ≤ s.N.R^(0.001:ℝ))
    {ι : Type} [Fintype ι] (μ : Law ι) (b : ι → E d) (proxy : Proxy μ b (s.N.R^45/s.N.J))
    (x : ι → E d) (hx : ∀ i, ‖x i-s.w‖ ≤ s.N.power 3) :
    let F := s.B ε t 1
    μ.ex (fun i => ‖(fderiv ℝ F (x i)-fderiv ℝ F s.w) (A (b i))‖^2) ≤ 1 / s.N.power 400 := by
  rw [s.B_one]
  let V := s.K.A s.N.c ε t s.w
  let y := fun i => s.K.solve s.N.c ε t (x i)
  let a := s.K.solve s.N.c ε t s.w
  have q := div_pos (s.N.power_pos 49) s.N.Jp
  have h := observe s.K s.N.cp s.N.c2 adm.1.tp q μ (fun i => V (A (b i))) y
    (s.substitute_direction adm A op μ b proxy) a a s.N.samples s.N.samples_min
  have u := μ.ex_mono (fun i => s.sample_cost into adm (hx i))
  rw [μ.ex_const] at u
  have e := h.trans (mul_le_mul_of_nonneg_left u (mul_nonneg (by norm_num) q.le))
  have k := μ.ex_mono (fun i =>
    s.K.B_direction s.N.cp adm.1.ep adm.1.e1 adm.1.tp (x i) s.w (A (b i)))
  rw [μ.ex_const_mul] at k
  exact k.trans ((mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 4)).trans
    s.N.observation_cost)

omit [Fintype G] in
theorem on_segment {r : ℝ} (rp : 0 < r) (hi : r ≤ s.N.R^(0.4:ℝ))
    (a : E d) (near : ‖a-s.w‖ ≤ 100*s.N.R^(0.001:ℝ)*r)
    (A : E d →L[ℝ] E d) (op : ‖A‖ ≤ s.N.R^(0.001:ℝ))
    (v : E d) (b : ‖v‖ ≤ 100) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ‖a+(u*r) • A v-s.w‖ ≤ s.N.power 3 := by
  have k := (A.le_opNorm v).trans (mul_le_mul op b (norm_nonneg v)
    (rpow_nonneg s.N.Rp.le _))
  have m : ‖(u*r) • A v‖ ≤ 100*s.N.R^(0.001:ℝ)*r := by
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hu.1 rp.le)]
    have e := mul_le_mul_of_nonneg_right hu.2 rp.le
    rw [one_mul] at e
    exact (mul_le_mul e k (norm_nonneg _) rp.le).trans_eq (by ring)
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans (by linarith only [m,near,s.N.small_motion rp hi])

end Frame

end BabaiDiameter.LogLog.Bridge
