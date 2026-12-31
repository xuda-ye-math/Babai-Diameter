import BabaiDiameter.LogLog.WindowSelect

/-! The lifetime, density and entropy budgets used at a selected index. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window
open Real

noncomputable def pathCap (X R : ℝ) (j : ℕ) := cap X R j + X^2 + log 2

namespace Run
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r j : ℕ}
  (h : Run k X S v R A r)
include h

theorem pathCap_lower (j : ℕ) : 0 ≤ pathCap X R j := by
  have xp := h.reg.positive
  unfold pathCap cap
  have p : 0 ≤ log 2 := log_nonneg (by norm_num)
  have o := h.off.1
  positivity

theorem pathCap_fit (hj : j ≤ rows X + 1) : pathCap X R j ≤ X^8 := by
  have le := (density_bounds h.reg h.off hj).2
  unfold pathCap
  have large := h.reg.large
  linarith only [le,large,log_two_lt_d9,le_self_pow₀ h.reg.xpos (by decide : 2 ≠ 0),
    mul_le_mul_of_nonneg_right (by linarith : 10 ≤ X) (sq_nonneg X),
    pow_le_pow_right₀ h.reg.xpos (by decide : 3 ≤ 8)]

theorem pathCap_upper (hj : j ≤ rows X + 1) : 2 * pathCap X R j + X^2 + 4 ≤ X^9 := by
  have xp := h.reg.positive
  linarith only [h.pathCap_fit hj,h.reg.large,
    mul_le_mul_of_nonneg_right (by linarith [h.reg.large] : 10 ≤ X) (pow_nonneg xp.le 8),
    pow_le_pow_right₀ h.reg.xpos (by decide : 2 ≤ 8),le_self_pow₀ h.reg.xpos (by decide : 8 ≠ 0)]

theorem lifetime_budget (hj : j ≤ rows X + 1) :
    2*walkScale k X * (pathCap X R j + 2) ≤ pathBudget k X := by
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [h.pathCap_upper hj,sq_nonneg X,
      pow_le_pow_right₀ h.reg.xpos (by decide : 9 ≤ 12)]) h.reg.walkScale_pos.le

theorem pathCap_room (j : ℕ) : 2 * exp (pathCap X R j) * 2 ≤ exp (Window.cap X R (j+1)) := by
  have xu : 10 ≤ X := by linarith [h.reg.large]
  have u := mul_le_mul_of_nonneg_right xu (sq_nonneg X)
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by norm_num),
    log_mul (by norm_num) (exp_pos _).ne',log_exp,cap_succ,pathCap]
  linarith only [u,log_two_lt_d9,one_le_pow₀ h.reg.xpos (n:=2)]

theorem alphabet_nonempty : A.Nonempty := ⟨1,h.adm.unit⟩
noncomputable def letters : Law G := unifOn A h.alphabet_nonempty
noncomputable def smoothLaw : Law G := geometric h.letters h.reg.walkScale_large

theorem symmetry : SymmetricLaw h.letters := by
  intro s
  have inv : s⁻¹ ∈ A ↔ s ∈ A :=
    ⟨fun e => by simpa using h.adm.inv _ e,h.adm.inv s⟩
  unfold letters
  simp only [mass_unifOn,inv]

theorem smooth_dominated {μ : Law G} {c : ℝ} (hd : Dominated μ h.reference c) (hc : 0 ≤ c) :
    Dominated (convolve h.smoothLaw μ) h.reference (c * 2) :=
  (hd.convolve_left h.smoothLaw).trans hc (geometric_double h.letters h.reg.walkScale_large)

theorem tilt_of_dominated {τ : Law G} (hd : Dominated τ h.reference (exp (Window.cap X R j)*2)) :
    Tilt h.letters τ (2*walkScale k X) (pathCap X R j) := by
  refine ⟨h.reg.twice_walkScale, hd.mono ?_⟩
  rw [pathCap,exp_add,exp_log (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_add_of_nonneg_right (sq_nonneg X)))
    (by norm_num)

theorem tilt_translate {τ : Law G} (hd : Dominated τ h.reference (exp (Window.cap X R j)*2))
    {x : G} (hx : x ∈ Vtlean.NonVN.ball A (⌈2*X⌉₊:ℝ)) :
    Tilt h.letters (τ.map (fun g => g*x)) (2*walkScale k X) (pathCap X R j) := by
  have tr := (reference_translation h.reg h.adm h.small hx).1
  refine ⟨h.reg.twice_walkScale,
    ((hd.map (fun g => g*x)).trans (by positivity) tr).mono ?_⟩
  rw [pathCap,exp_add,exp_add,exp_log (by norm_num : (0:ℝ) < 2)]
  exact le_of_eq (by ring)

end Run
end BabaiDiameter.LogLog.Window

/-! Occupations corresponding to the two endpoints of the selected commutator. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Run
open Real

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  (h : Run k X S v R A r) {τ : Law G}
  (hj : j ≤ rows X + 1) (T : Tilt h.letters τ (2*walkScale k X) (pathCap X R j))

include hj in
theorem path_total : T.total ≤ pathBudget k X :=
  (T.total_bound (h.pathCap_lower j)).trans (h.lifetime_budget hj)

noncomputable def visits (hj : j ≤ rows X + 1)
    (T : Tilt h.letters τ (2*walkScale k X) (pathCap X R j)) : Law G :=
  T.padded h.reg.pathBudget_pos (h.path_total hj T)

theorem visits_cap :
    Dominated (h.visits hj T) h.reference (2 * exp (pathCap X R j)) :=
  T.padded_domination _ _ h.reg.pathBudget_min (h.pathCap_lower j)

theorem visits_smoothed :
    Dominated (convolve h.smoothLaw (h.visits hj T)) h.reference (exp (Window.cap X R (j+1))) :=
  (h.smooth_dominated (h.visits_cap hj T) (by positivity)).mono (h.pathCap_room j)

include T in
theorem endpoint_cap :
    Dominated τ h.reference (exp (Window.cap X R (j+1))) := by
  apply T.cap.mono
  linarith only [h.pathCap_room j,exp_pos (pathCap X R j)]

theorem visits_transfer (f w : G → ℝ) (hw : ∀ g s, s ∈ A → (f (s*g) - f g)^2 ≤ w g)
    (nw : ∀ g, 0 ≤ w g) :
    (τ.ex f - f 1)^2 ≤ X^9 * (pathBudget k X * (h.visits hj T).ex w) := by
  have cond (g s : G) (hs : 0 < h.letters.mass s) : (f (s*g) - f g)^2 ≤ w g := by
    apply hw
    by_contra bad
    simp [letters,mass_unifOn,bad] at hs
  have le := Window.transfer h.reg h.adm h.vol h.ambient (h.pathCap_fit hj) T h.reg.pathBudget_pos (h.path_total hj T) h.symmetry
    (h.pathCap_lower j) f w cond nw
  exact le.trans (mul_le_mul_of_nonneg_right
    (by linarith only [h.pathCap_upper hj])
    (mul_nonneg h.reg.pathBudget_pos.le ((h.visits hj T).ex_nonneg _ nw)))

namespace Selected
variable {h} (s : h.Selected i j m)

noncomputable def plusLaw : Law G := s.uniform.choose
noncomputable def minusLaw : Law G := s.uniform.choose_spec.choose
noncomputable def principal : Law G := convolve h.smoothLaw s.plusLaw
noncomputable def secondary : Law G := convolve h.smoothLaw s.minusLaw
noncomputable def translated : Law G := s.principal.map fun g => g * h.conjugator i

theorem plus_cap : Dominated s.plusLaw h.reference (exp (Window.cap X R j)) :=
  s.uniform.choose_spec.choose_spec.1

theorem minus_cap : Dominated s.minusLaw h.reference (exp (Window.cap X R j)) :=
  s.uniform.choose_spec.choose_spec.2.1

theorem saddle {z : G → ℝ} (hz : z ∈ centers v (width X j)) :
    h.pair i j m ≤ s.plusLaw.ex (quadratic v (h.witness (i+1)) z) +
      weight m * s.minusLaw.ex (quadratic v (h.witness i) z) :=
  s.uniform.choose_spec.choose_spec.2.2 z hz

theorem principal_cap : Dominated s.principal h.reference (exp (Window.cap X R j)*2) :=
  h.smooth_dominated s.plus_cap (exp_pos _).le

theorem primary_path : Tilt h.letters s.principal (2*walkScale k X) (pathCap X R j) :=
  h.tilt_of_dominated s.principal_cap

theorem translated_path : Tilt h.letters s.translated (2*walkScale k X) (pathCap X R j) :=
  h.tilt_translate s.principal_cap (h.recurrence s.depth).1

theorem principal_next : Dominated s.principal h.reference (exp (Window.cap X R (j+1))) :=
  h.endpoint_cap s.primary_path

theorem secondary_next : Dominated s.secondary h.reference (exp (Window.cap X R (j+1))) :=
  h.endpoint_cap (h.tilt_of_dominated (h.smooth_dominated s.minus_cap (exp_pos _).le))

theorem translated_next : Dominated s.translated h.reference (exp (Window.cap X R (j+1))) :=
  h.endpoint_cap s.translated_path

noncomputable def primaryVisits : Law G :=
  h.visits (s.cap.le.trans (Nat.le_succ _)) s.primary_path

noncomputable def translatedVisits : Law G :=
  h.visits (s.cap.le.trans (Nat.le_succ _)) s.translated_path

theorem primaryVisits_cap :
    Dominated (convolve h.smoothLaw s.primaryVisits) h.reference (exp (Window.cap X R (j+1))) :=
  h.visits_smoothed _ s.primary_path

theorem translatedVisits_cap :
    Dominated (convolve h.smoothLaw s.translatedVisits) h.reference (exp (Window.cap X R (j+1))) :=
  h.visits_smoothed _ s.translated_path

end Selected
end BabaiDiameter.LogLog.Window.Run

namespace BabaiDiameter.LogLog.Window.Run.Selected
open Real
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} (s : h.Selected i j m)

noncomputable def components : Mixture G where
  main := signedOrbit s.principal (h.witness (i+1))
  other := signedOrbit s.secondary (h.witness i)
  first := signedOrbit s.principal (h.witness i)
  second := signedOrbit s.translated (h.witness i)
  third := signedOrbit (convolve h.smoothLaw s.primaryVisits) (h.witness i)
  fourth := signedOrbit (convolve h.smoothLaw s.translatedVisits) (h.witness i)

noncomputable def stepLaw : Law G :=
  s.components.law (weight_pos m).le (minorWeight_pos k X).le

theorem step_symmetric : SymmetricLaw s.stepLaw :=
  s.components.symmetric _ _ (symmetrize_symmetric _) (symmetrize_symmetric _)
    (symmetrize_symmetric _) (symmetrize_symmetric _) (symmetrize_symmetric _)
    (symmetrize_symmetric _)

theorem translated_eq : s.translated =
    convolve h.smoothLaw (s.plusLaw.map fun g => g*h.conjugator i) := by
  rw [translated,principal,← convolve_point_right,← convolve_point_right,convolve_assoc]

theorem step_conjugation {a : ℝ} (ha : 1 < a) (less : a < walkScale k X) :
    ConjugationBound (geometric h.letters ha) s.stepLaw ((1-a / walkScale k X)⁻¹) := by
  have dm := geometric_domination h.letters h.reg.walkScale_large ha less
  refine s.components.conjugation _ _ (signedOrbit_smooth dm s.plusLaw _)
    (signedOrbit_smooth dm s.minusLaw _) (signedOrbit_smooth dm s.plusLaw _) ?_
    (signedOrbit_smooth dm s.primaryVisits _) (signedOrbit_smooth dm s.translatedVisits _)
  change ConjugationBound _ (signedOrbit s.translated _) _
  rw [s.translated_eq]
  exact signedOrbit_smooth dm _ _

theorem step_ex (f : G → ℝ) :
    stepWeight k X m * s.stepLaw.ex f =
      s.components.main.ex f + weight m * s.components.other.ex f +
        minorWeight k X * (s.components.first.ex f + s.components.second.ex f +
          s.components.third.ex f + s.components.fourth.ex f) :=
  s.components.scale _ _ f

theorem step_component (f : G → ℝ) (hf : ∀ g, 0 ≤ f g) :
    let Z := stepWeight k X m * s.stepLaw.ex f
    s.components.main.ex f ≤ Z ∧ weight m * s.components.other.ex f ≤ Z ∧
    minorWeight k X * s.components.first.ex f ≤ Z ∧ minorWeight k X * s.components.second.ex f ≤ Z ∧
    minorWeight k X * s.components.third.ex f ≤ Z ∧ minorWeight k X * s.components.fourth.ex f ≤ Z :=
  s.components.component _ _ f hf

end BabaiDiameter.LogLog.Window.Run.Selected
