import BabaiDiameter.Correction.Improvement
import BabaiDiameter.Correction.Compact

/-! A minimizer of the multiplicative defect has zero defect. -/
set_option autoImplicit false
namespace BabaiDiameter.Correction
open Matrix HS
open scoped Matrix.Norms.L2Operator
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I] {δ : ℝ}

variable {f : G → Matrix I I ℂ}

theorem Almost.complete [Finite G] (p : Almost f δ) (small : δ ≤ 1/16) :
    ∃ g : G → Matrix I I ℂ, Almost g 0 ∧ ∀ x, (g x - f x).opNorm ≤ 4*δ := by
  let : Fintype G := Fintype.ofFinite G
  have hn := (opNorm_nonneg _).trans (p.error 1 1)
  have init : (f,δ) ∈ budget f δ := by
    exact ⟨⟨hn,le_rfl⟩,p,fun x => by simp⟩
  obtain ⟨⟨g,e⟩,⟨⟨en,le⟩,a,b⟩,best⟩ :=
    (compact_budget f δ).exists_isMinOn ⟨_,init⟩ continuous_snd.continuousOn
  change 0 ≤ e at en
  change e ≤ δ at le
  change Almost g e at a
  change ∀ x, (g x - f x).opNorm ≤ 4*(δ-e) at b
  obtain ⟨c,d⟩ := a.step (le.trans small)
  have step : (improve g,e/2) ∈ budget f δ := by
    refine ⟨⟨div_nonneg en (by norm_num),(half_le_self en).trans le⟩,c,fun x => ?_⟩
    exact ((opNorm_sub_le_add_sub _ _ _).trans (add_le_add (d x) (b x))).trans_eq (by dsimp; ring)
  have u : e ≤ e/2 := best step
  have ez : e = 0 := by linarith only [u,en]
  subst e
  exact ⟨g,a,by simpa only [sub_zero] using b⟩

end BabaiDiameter.Correction
