import BabaiDiameter.LogLog.BridgeTableData

/-! Every conjugacy test gives a displacement bound on the corresponding word ball. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Road

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

open Vtlean.NonVN
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}
variable (p : Road N U v f)

theorem radius_root (N : Scale) (i : ℕ) : radius N i ≤ N.R^(1/3:ℝ) :=
  rpow_le_rpow_of_exponent_le N.R1 (sub_le_self _ (Nat.cast_nonneg _))

theorem radius_le (N : Scale) (i : ℕ) : radius N i ≤ N.R :=
  (radius_root _ _).trans (rpow_le_self_of_one_le N.R1 (by norm_num))

theorem word_test {i : ℕ} {F : Finset G} {c l : ℝ} (hl : 0 ≤ l)
    {a : G} (ha : a ∈ F) {y : G} (hy : y ∈ ball (p.table i F c) l) :
    ‖U (a*y*a⁻¹) (p.z i)-p.z i‖ ≤ l * radius N i := by
  obtain ⟨w,e,h,rfl⟩ := (mem_ball_iff hl).mp hy
  apply le_trans _ (mul_le_mul_of_nonneg_right h (radius_pos N i).le)
  clear h hy
  induction w with
  | nil =>
    rw [List.prod_nil,mul_one,mul_inv_cancel,map_one,List.length_nil,Nat.cast_zero,zero_mul]
    change ‖p.z i-p.z i‖ ≤ _
    rw [sub_self,norm_zero]
  | cons x w ih =>
    rw [List.forall_mem_cons] at e
    have hx : x ∈ p.table i F c := e.1.elim id (fun h => by simpa using p.table_inv h)
    have b := (p.mem_table.mp hx).2 a ha
    rw [List.prod_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm,
      show a*(x*w.prod)*a⁻¹ = (a*x*a⁻¹)*(a*w.prod*a⁻¹) by group]
    exact (Contract.δ_mul_le U _ _ _).trans (add_le_add b (ih e.2))

omit [Fintype G] in
theorem move_center (x y : E d) (g : G) : ‖U g x-x‖ ≤ ‖U g y-y‖ + 2*‖y-x‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub (U g x) (U g y) x
  rw [←map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev x y] at h
  linarith only [h,norm_sub_le_norm_sub_add_norm_sub (U g y) y x]

theorem table_words {i : ℕ} (hi : i ≤ N.m) {F : Finset G} (one : 1 ∈ F)
    {c l : ℝ} (_hc : 0 ≤ c) (hl : 0 ≤ l) (le : l ≤ N.R^31) :
    ∀ y ∈ ball (p.table i F c) l, ‖U y v-v‖ ≤ N.R^1200 := by
  intro y hy
  have u := p.word_test hl one hy
  rw [one_mul,inv_one,mul_one] at u
  have t := mul_le_mul le (radius_le N i) (radius_pos N i).le (pow_nonneg N.Rp.le _)
  rw [←pow_succ] at t
  have a := (u.trans t).trans (pow_le_pow_right₀ N.R1 (by decide : 32 ≤ 1153))
  have b := (N.power_absorb (by linarith only [N.R_large] : 3 ≤ N.R) 1153).trans
    (N.power_mono (by decide : 1154 ≤ 1200))
  rw [N.power_eq,N.power_eq] at b
  exact (move_center v (p.z i) y).trans (by linarith only [a,b,p.shift i hi])

end BabaiDiameter.LogLog.Bridge.Road
