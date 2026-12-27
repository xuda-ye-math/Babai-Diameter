import BabaiDiameter.HS.Mix
import BabaiDiameter.Posterior.Mixture

/-! Upper moment bounds are convex in a translation law and control squared means. -/
set_option autoImplicit false
namespace BabaiDiameter.HS
open Matrix Moments Conjugacy Posterior
variable {I J α β : Type*} [Fintype I] [Fintype J] (μ : Law α)
  (v : α → Matrix I J ℂ) {t : ℝ} {j : ℕ}

noncomputable def corr (μ : Law α) (v : α → Matrix I J ℂ) (j : ℕ) :=
  moment μ (fun a => vec (v a)) j

theorem corr_eq :
    corr μ v j = (μ.prod μ).ex (fun p => ‖pair (v p.1) (v p.2)‖^j) := by
  simp only [corr,moment,vec_ip]

theorem avg_identity : (avg μ v).frobeniusNorm^2 =
    (μ.prod μ).ex (fun p => dot (v p.1) (v p.2)) := by
  rw [← dot_self,avg_dot,Law.ex_prod]
  exact μ.ex_congr fun _ => dot_avg _ _ _

theorem avg_le (jp : j ≠ 0) (tn : 0 ≤ t) (bd : corr μ v j ≤ t^j) :
    (avg μ v).frobeniusNorm^2 ≤ t := by
  rw [avg_identity]
  rw [corr_eq] at bd
  apply le_trans _ (moment_mean _ jp tn (fun _ _ => norm_nonneg _) bd)
  exact Law.ex_mono _ fun _ => Complex.re_le_norm _

theorem corr_mix [Fintype β] (ρ : Law β) (w : β → α → Matrix I J ℂ)
    (bd : ∀ b ∈ ρ.support, corr μ (w b) j ≤ t ^ j) :
    corr μ (fun a => mix ρ (fun b => w b a)) j ≤ t^j := by
  rw [corr_eq]
  simp only [pair_mix]
  apply le_trans ((μ.prod μ).ex_mono
    (fun p => cx_pow ρ j (fun b => pair (w b p.1) (w b p.2))))
  rw [Law.ex_comm]
  exact ρ.ex_le_const_support fun b hb => (corr_eq μ (w b)).symm.trans_le (bd b hb)

theorem corr_low {ρ : Law β} (q : β → Law α)
    (jp : j ≠ 0) (tn : 0 ≤ t) (bd : ρ.ex (fun b => corr (q b) v j) ≤ t^j) :
    ρ.ex (fun b => (avg (q b) v).frobeniusNorm^2) ≤ t := by
  apply moment_mean _ jp tn (fun _ _ => sq_nonneg _)
  apply le_trans _ bd
  refine ρ.ex_mono fun b => ?_
  rw [avg_identity,corr_eq]
  apply le_trans _ (ex_pow (f := fun p => ‖pair (v p.1) (v p.2)‖) ((q b).prod (q b)) j
    (fun _ _ => norm_nonneg _))
  apply pow_le_pow_left₀ (by rw [← avg_identity]; positivity)
  exact Law.ex_mono _ fun _ => Complex.re_le_norm _

end BabaiDiameter.HS
