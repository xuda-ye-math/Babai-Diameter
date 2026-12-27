import BabaiDiameter.Walk.Budget

/-! Occupations corresponding to the two endpoints of the selected commutator. -/
set_option autoImplicit false
namespace BabaiDiameter.FailedWindow
open Real

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  (h : FailedWindow k X S v R A r) {τ : Law G}
  (hj : j ≤ gridSize X + 1) (T : Tilt h.letters τ (2*walkScale k X) (pathCap X j))

include hj in
theorem path_total : T.total ≤ pathBudget k X :=
  (T.total_bound (h.critical.regime.pathCap_lower j)).trans (h.critical.regime.lifetime_budget hj)

noncomputable def visits (hj : j ≤ gridSize X + 1)
    (T : Tilt h.letters τ (2*walkScale k X) (pathCap X j)) : Law G :=
  T.padded h.critical.regime.pathBudget_pos (h.path_total hj T)

theorem visits_cap :
    Dominated (h.visits hj T) h.reference (2 * exp (pathCap X j)) :=
  T.padded_domination _ _ h.critical.regime.pathBudget_min (h.critical.regime.pathCap_lower j)

theorem visits_smoothed :
    Dominated (convolve h.smoothLaw (h.visits hj T)) h.reference (exp (gridCap X (j+1))) :=
  (h.smooth_dominated (h.visits_cap hj T) (by positivity)).mono (h.critical.regime.pathCap_room j)

include T in
theorem endpoint_cap :
    Dominated τ h.reference (exp (gridCap X (j+1))) := by
  apply T.cap.mono
  linarith only [h.critical.regime.pathCap_room j,exp_pos (pathCap X j)]

theorem visits_transfer (f w : G → ℝ) (hw : ∀ g s, s ∈ A → (f (s*g) - f g)^2 ≤ w g)
    (nw : ∀ g, 0 ≤ w g) :
    (τ.ex f - f 1)^2 ≤ X^9 * (pathBudget k X * (h.visits hj T).ex w) := by
  have cond (g s : G) (hs : 0 < h.letters.mass s) : (f (s*g) - f g)^2 ≤ w g := by
    apply hw
    by_contra bad
    simp [letters,mass_unifOn,bad] at hs
  have le := T.transfer h.critical.regime.pathBudget_pos (h.path_total hj T) h.symmetry
    (h.critical.regime.pathCap_lower j) f w cond nw
  have size := h.critical.size
  rw [Nat.card_eq_fintype_card] at size
  exact le.trans (mul_le_mul_of_nonneg_right
    (by linarith only [size,h.critical.regime.pathCap_upper hj])
    (mul_nonneg h.critical.regime.pathBudget_pos.le ((h.visits hj T).ex_nonneg _ nw)))

namespace Selected
variable {h} (s : h.Selected i j m)

noncomputable def plusLaw : Law G := s.uniform.choose
noncomputable def minusLaw : Law G := s.uniform.choose_spec.choose
noncomputable def principal : Law G := convolve h.smoothLaw s.plusLaw
noncomputable def secondary : Law G := convolve h.smoothLaw s.minusLaw
noncomputable def translated : Law G := s.principal.map fun g => g * h.conjugator i

theorem plus_cap : Dominated s.plusLaw h.reference (exp (gridCap X j)) :=
  s.uniform.choose_spec.choose_spec.1

theorem minus_cap : Dominated s.minusLaw h.reference (exp (gridCap X j)) :=
  s.uniform.choose_spec.choose_spec.2.1

theorem saddle {z : G → ℝ} (hz : z ∈ centers v (gridCenter X j)) :
    h.pair i j m ≤ s.plusLaw.ex (quadratic v (h.witness (i+1)) z) +
      weight m * s.minusLaw.ex (quadratic v (h.witness i) z) :=
  s.uniform.choose_spec.choose_spec.2.2 z hz

theorem principal_cap : Dominated s.principal h.reference (exp (gridCap X j)*2) :=
  h.smooth_dominated s.plus_cap (exp_pos _).le

theorem primary_path : Tilt h.letters s.principal (2*walkScale k X) (pathCap X j) :=
  h.tilt_of_dominated s.principal_cap

theorem translated_path : Tilt h.letters s.translated (2*walkScale k X) (pathCap X j) :=
  h.tilt_translate s.principal_cap (h.recurrence s.depth).1

theorem principal_next : Dominated s.principal h.reference (exp (gridCap X (j+1))) :=
  h.endpoint_cap s.primary_path

theorem secondary_next : Dominated s.secondary h.reference (exp (gridCap X (j+1))) :=
  h.endpoint_cap (h.tilt_of_dominated (h.smooth_dominated s.minus_cap (exp_pos _).le))

theorem translated_next : Dominated s.translated h.reference (exp (gridCap X (j+1))) :=
  h.endpoint_cap s.translated_path

noncomputable def primaryVisits : Law G :=
  h.visits (s.cap.le.trans (Nat.le_succ _)) s.primary_path

noncomputable def translatedVisits : Law G :=
  h.visits (s.cap.le.trans (Nat.le_succ _)) s.translated_path

theorem primaryVisits_cap :
    Dominated (convolve h.smoothLaw s.primaryVisits) h.reference (exp (gridCap X (j+1))) :=
  h.visits_smoothed _ s.primary_path

theorem translatedVisits_cap :
    Dominated (convolve h.smoothLaw s.translatedVisits) h.reference (exp (gridCap X (j+1))) :=
  h.visits_smoothed _ s.translated_path

end Selected
end BabaiDiameter.FailedWindow
