import BabaiDiameter.Energy.Polytope
import BabaiDiameter.Floor.Dominate

/-! Compact probability simplices on prescribed finite supports. -/
set_option autoImplicit false
namespace BabaiDiameter.Averaging
open Real Finset
variable {α : Type*} [Fintype α] {A : Finset α} (a : A.Nonempty) {μ : Law α}

omit [Fintype α] in
include a in
theorem log_nn : 0 ≤ log (A.card:ℝ) :=
  log_nonneg (by exact_mod_cast (show 1 ≤ A.card from card_pos.mpr a))

omit [Fintype α] in
theorem supported_iff :
    Dominated μ (unifOn A a) (exp (log (A.card:ℝ))) ↔ μ.support ⊆ A := by
  classical
  constructor
  · intro dom x hx
    by_contra no
    have neg := dom x
    rw [mass_unifOn,ite_eq_right no,mul_zero] at neg
    exact not_lt_of_ge neg (Law.mass_pos hx)
  · intro sub
    rw [exp_log (Nat.cast_pos.mpr (card_pos.mpr a))]
    simpa only [one_mul] using (show Diffuse μ 1 from μ.mass_le_one).dominated a sub

noncomputable def simplex {A : Finset α} (a : A.Nonempty) :=
  lawPolytope (unifOn A a) (log (A.card:ℝ))

theorem simplex_compact : IsCompact (simplex a) := lawPolytope_compact _ _
theorem simplex_convex : Convex ℝ (simplex a) := lawPolytope_convex _ _
theorem simplex_ne : (simplex a).Nonempty := lawPolytope_nonempty _ (log_nn a)

theorem simplex_mass (sub : μ.support ⊆ A) : μ.mass ∈ simplex a :=
  mass_mem_iff.mpr ((supported_iff a).mpr sub)

theorem simplex_of {z : α → ℝ} (hz : z ∈ simplex a) :
    ∃ μ : Law α, μ.support ⊆ A ∧ μ.mass = z := by
  obtain ⟨μ,dom,eq⟩ := law_of_mem hz
  exact ⟨μ,(supported_iff a).mp dom,eq⟩

omit [Fintype α] in
theorem pure_sub {x : α} (hx : x ∈ A) : (Law.pure x).support ⊆ A := by
  classical
  simpa using hx

theorem pure_simplex {x : α} (hx : x ∈ A) : (Law.pure x).mass ∈ simplex a :=
  simplex_mass a (pure_sub hx)

end BabaiDiameter.Averaging
