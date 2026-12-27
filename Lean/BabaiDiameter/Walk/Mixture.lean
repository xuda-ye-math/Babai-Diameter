import BabaiDiameter.Walk.Symmetric

/-! A probability mixture with two distinguished terms and four equally
weighted auxiliary terms. Duplicate laws have separate contributions. -/
set_option autoImplicit false
namespace BabaiDiameter
open Finset

noncomputable def normalizer (t u : ℝ) := 1 + t + 4*u

theorem normalizer_pos {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 < normalizer t u := by unfold normalizer; positivity

structure Mixture (G : Type*) where
  main : Law G
  other : Law G
  first : Law G
  second : Law G
  third : Law G
  fourth : Law G

namespace Mixture
variable {G : Type*} [Fintype G] {t u C : ℝ} (M : Mixture G) (ht : 0 ≤ t) (hu : 0 ≤ u)

noncomputable def weighted (t u : ℝ) (v : Law G → ℝ) :=
  v M.main + t * v M.other +
    u * (v M.first + v M.second + v M.third + v M.fourth)

noncomputable def law (ht : 0 ≤ t) (hu : 0 ≤ u) : Law G :=
  Law.ofMass (fun g => M.weighted t u (fun μ => μ.mass g) / normalizer t u)
    (fun g => div_nonneg (by
      unfold weighted
      have nn (μ : Law G) := μ.mass_nonneg g
      exact add_nonneg (add_nonneg (nn _) (mul_nonneg ht (nn _))) (mul_nonneg hu
        (add_nonneg (add_nonneg (add_nonneg (nn _) (nn _)) (nn _)) (nn _))))
      (normalizer_pos ht hu).le)
    (by
      simp only [weighted,← sum_div,sum_add_distrib,← mul_sum,Law.sum_mass]
      apply (div_eq_iff (normalizer_pos ht hu).ne').mpr
      unfold normalizer
      ring)

theorem expectation (f : G → ℝ) :
    (M.law ht hu).ex f = M.weighted t u (fun μ => μ.ex f) / normalizer t u := by
  simp only [law,Law.ex_eq_sum_mass,Law.mass_ofMass,weighted,div_mul_eq_mul_div,← sum_div,
    add_mul,mul_assoc,sum_add_distrib,← mul_sum]

theorem scale (f : G → ℝ) :
    normalizer t u * (M.law ht hu).ex f = M.weighted t u (fun μ => μ.ex f) := by
  rw [M.expectation,mul_div_cancel₀ _ (normalizer_pos ht hu).ne']

theorem component (f : G → ℝ) (hf : ∀ g, 0 ≤ f g) :
    let Z := normalizer t u * (M.law ht hu).ex f
    M.main.ex f ≤ Z ∧ t * M.other.ex f ≤ Z ∧ u * M.first.ex f ≤ Z ∧
    u * M.second.ex f ≤ Z ∧ u * M.third.ex f ≤ Z ∧ u * M.fourth.ex f ≤ Z := by
  dsimp only
  rw [M.scale,weighted]
  have a := M.main.ex_nonneg f hf
  have b := mul_nonneg ht (M.other.ex_nonneg f hf)
  have c := mul_nonneg hu (M.first.ex_nonneg f hf)
  have d := mul_nonneg hu (M.second.ex_nonneg f hf)
  have e := mul_nonneg hu (M.third.ex_nonneg f hf)
  have l := mul_nonneg hu (M.fourth.ex_nonneg f hf)
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

variable [Group G]

theorem symmetric (a : SymmetricLaw M.main) (b : SymmetricLaw M.other)
    (c : SymmetricLaw M.first) (d : SymmetricLaw M.second)
    (e : SymmetricLaw M.third) (l : SymmetricLaw M.fourth) :
    SymmetricLaw (M.law ht hu) := by
  intro g
  simp only [law,Law.mass_ofMass,weighted,a g,b g,c g,d g,e g,l g]

theorem conjugation {δ : Law G}
    (a : ConjugationBound δ M.main C) (b : ConjugationBound δ M.other C)
    (c : ConjugationBound δ M.first C) (d : ConjugationBound δ M.second C)
    (e : ConjugationBound δ M.third C) (l : ConjugationBound δ M.fourth C) :
    ConjugationBound δ (M.law ht hu) C := by
  intro f hf
  simp only [M.expectation,weighted,Law.ex_div_const,Law.ex_add,Law.ex_const_mul,mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (normalizer_pos ht hu).le
  apply le_trans (add_le_add
    (add_le_add (a f hf) (mul_le_mul_of_nonneg_left (b f hf) ht))
    (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (c f hf) (d f hf)) (e f hf)) (l f hf)) hu))
  exact le_of_eq (by ring)

end Mixture
end BabaiDiameter
