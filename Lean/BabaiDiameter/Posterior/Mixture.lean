import BabaiDiameter.Posterior.Observation
import BabaiDiameter.Posterior.Jensen

/-! Remove an observation by Jensen applied to the exact Gram factor. -/
set_option autoImplicit false
namespace BabaiDiameter.Posterior
open Moments Conjugacy
variable {α β γ I : Type*} [Fintype I] (μ : Law α)

theorem moment_map (X : α → β) (v : β → I → ℂ) (j : ℕ) :
    moment (μ.map X) v j = moment μ (fun a => v (X a)) j := by
  simp only [moment,Law.ex_prod,Law.ex_map]

theorem moment_bind (q : α → Law β) (v : β → I → ℂ) (m : ℕ) :
    moment (μ.bind q) v (2*m) ≤ μ.ex (fun a => moment (q a) v (2*m)) := by
  obtain ⟨ν,h⟩ := exists_design I
  have eq (ρ : Law β) : moment ρ v (2*m) = (tapeLaw ν m).ex
      (fun z => ‖cx ρ (fun b => kernel (v b) z)‖^2) := (integrated_square ρ v m h).symm
  rw [eq]
  simp only [eq,cx_bind]
  rw [Law.ex_comm μ]
  exact Law.ex_mono _ fun _ => cx_pow _ _ _

theorem remove (U : α → β) (Z : α → γ)
    (v : β → I → ℂ) (w : α → I → ℂ)
    (same : ∀ a ∈ μ.support, ∀ b ∈ μ.support, Z a = Z b →
      ip (w a) (w b) = ip (v (U a)) (v (U b))) (m : ℕ) :
    moment μ w (2*m) ≤ (μ.map Z).ex
      (fun z => moment (samples μ U Z z) v (2*m)) := by
  have e := moment_bind (μ.map Z) (fun z => μ.cond (Z · = z)) w m
  rw [Law.map_bind_cond] at e
  apply e.trans_eq
  refine Law.ex_congr_support _ fun z hz => ?_
  have pos : 0 < μ.pr (Z · = z) := Law.mass_pos hz
  rw [samples,moment_map,moment,moment]
  refine Law.ex_congr_support _ fun p hp => ?_
  obtain ⟨l,r⟩ := Law.mem_support_prod.mp hp
  obtain ⟨a,ha⟩ := (Law.mem_support_cond pos).mp l
  obtain ⟨b,hb⟩ := (Law.mem_support_cond pos).mp r
  rw [same p.1 a p.2 b (ha.trans hb.symm)]

theorem moment_snd (ν : Law β) (v : β → I → ℂ) (j : ℕ) :
    moment (μ.prod ν) (fun a => v a.2) j = moment ν v j := by
  simp only [moment,Law.ex_prod,Law.ex_const]

theorem perturb {w v : α → I → ℂ} {t ε : ℝ} {j : ℕ} (tp : 0 < t) (en : 0 ≤ ε)
    (close : ∀ a ∈ μ.support, ∀ b ∈ μ.support,
      ‖ip (v a) (v b)‖ ≤ ‖ip (w a) (w b)‖ + ε)
    (bd : moment μ w j ≤ t^j) : moment μ v j ≤ (t+ε)^j := by
  apply add_bound (μ.prod μ) (f := fun p => ‖ip (w p.1) (w p.2)‖) tp en
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) _ bd
  exact fun p hp => close _ (Law.mem_support_prod.mp hp).1 _ (Law.mem_support_prod.mp hp).2

end BabaiDiameter.Posterior
