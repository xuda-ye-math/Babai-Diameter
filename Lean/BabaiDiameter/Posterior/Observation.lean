import BabaiDiameter.Conjugacy.Collision

/-! A finite observation with a reconstructible input controls the average posterior collision. -/
set_option autoImplicit false
namespace BabaiDiameter.Posterior
open Conjugacy Finset
variable {α β γ : Type*} (μ : Law α) (U : α → β) (Z : α → γ)

noncomputable def samples (z : γ) : Law β := (μ.cond (Z · = z)).map U

theorem sample_ex (φ : γ → β → ℝ) :
    (μ.map Z).ex (fun z => (samples μ U Z z).ex (φ z)) =
      μ.ex fun a => φ (Z a) (U a) := by
  simp only [samples,Law.ex_map (μ.cond _)]
  exact μ.ex_ex_cond Z (fun z a => φ z (U a))

theorem sample_support (z : γ) (hz : z ∈ (μ.map Z).support)
    {b : β} (hb : b ∈ (samples μ U Z z).support) :
    ∃ a ∈ μ.support, Z a = z ∧ U a = b := by
  obtain ⟨a,ha,rfl⟩ := Law.mem_support_map.mp hb
  exact ⟨a, (Law.mem_support_cond (show 0 < μ.pr (Z · = z) from Law.mass_pos hz)).mp ha
    |>.1, ((Law.mem_support_cond (show 0 < μ.pr (Z · = z) from Law.mass_pos hz)).mp ha).2,rfl⟩

theorem joint (z : γ) (b : β) :
    (μ.map Z).mass z * (samples μ U Z z).mass b =
      μ.pr (fun a => Z a = z ∧ U a = b) :=
  μ.pr_mul_pr_cond (Z · = z) (U · = b)

theorem reconstruct {p : ℝ}
    (inj : ∀ a b, Z a = Z b → U a = U b → a = b)
    (atom : ∀ a ∈ μ.support, μ.mass a ≤ p)
    (z : γ) (hz : z ∈ (μ.map Z).support) :
    (μ.map Z).mass z * collision (samples μ U Z z) ≤ p := by
  rw [collision_eq,← Law.ex_const_mul]
  refine Law.ex_le_const_support _ fun b hb => ?_
  obtain ⟨a,ha,ez,eu⟩ := sample_support μ U Z z hz hb
  rw [joint]
  apply le_trans _ (atom a ha)
  exact μ.pr_mono fun t ht => inj t a (ht.1.trans ez.symm) (ht.2.trans eu.symm)

theorem collision_bound {p : ℝ} {S : Finset γ}
    (inj : ∀ a b, Z a = Z b → U a = U b → a = b)
    (atom : ∀ a ∈ μ.support, μ.mass a ≤ p)
    (range : ∀ a ∈ μ.support, Z a ∈ S) :
    (μ.map Z).ex (fun z => collision (samples μ U Z z)) ≤ S.card*p := by
  have sub : (μ.map Z).support ⊆ S := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Law.mem_support_map.mp hz
    exact range a ha
  have nn : 0 ≤ p := by
    obtain ⟨a,ha⟩ := μ.support_nonempty
    exact (μ.mass_nonneg a).trans (atom a ha)
  rw [Law.ex_eq_sum_support]
  apply le_trans (sum_le_sum (reconstruct μ U Z inj atom))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) nn

end BabaiDiameter.Posterior
