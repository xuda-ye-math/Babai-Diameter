import BabaiDiameter.Walk.Convolution
import Mathlib.Topology.Sion

/-! The compact convex set of probability densities with a pointwise cap. -/
set_option autoImplicit false
namespace BabaiDiameter
open Finset Real
variable {α : Type*} [Fintype α] {μ ν : Law α} {b c : ℝ}

def lawPolytope (μ : Law α) (b : ℝ) : Set (α → ℝ) :=
  {p | (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧ ∀ x, p x ≤ exp b * μ.mass x}

theorem mass_mem_iff : ν.mass ∈ lawPolytope μ b ↔ Dominated ν μ (exp b) :=
  ⟨fun h => h.2.2,fun h => ⟨ν.mass_nonneg,ν.sum_mass,h⟩⟩

theorem lawPolytope_nonempty (μ : Law α) (hb : 0 ≤ b) : (lawPolytope μ b).Nonempty :=
  ⟨μ.mass,mass_mem_iff.mpr ((Dominated.refl _).mono (one_le_exp hb))⟩

theorem law_of_mem {p : α → ℝ} (hp : p ∈ lawPolytope μ b) :
    ∃ ν : Law α, Dominated ν μ (exp b) ∧ ν.mass = p := by
  let ν := Law.ofMass p hp.1 hp.2.1
  have eq : ν.mass = p := funext (fun _ => Law.mass_ofMass _ _ _ _)
  exact ⟨ν,mass_mem_iff.mp (eq.symm ▸ hp),eq⟩

theorem lawPolytope_compact (μ : Law α) (b : ℝ) : IsCompact (lawPolytope μ b) := by
  apply (isCompact_univ_pi (s := fun x => Set.Icc 0 (exp b * μ.mass x))
    (fun _ => isCompact_Icc)).of_isClosed_subset
  · simp only [lawPolytope,Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const))
  · exact fun p hp x _ => ⟨hp.1 x,hp.2.2 x⟩

theorem lawPolytope_convex (μ : Law α) (b : ℝ) : Convex ℝ (lawPolytope μ b) := by
  intro p hp q hq s t hs ht eq
  simp only [lawPolytope,Set.mem_ofPred_eq,Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun x => add_nonneg (mul_nonneg hs (hp.1 x)) (mul_nonneg ht (hq.1 x)),?_,?_⟩
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2.1, hq.2.1,mul_one,mul_one,eq]
  · intro x
    exact (add_le_add (mul_le_mul_of_nonneg_left (hp.2.2 x) hs)
      (mul_le_mul_of_nonneg_left (hq.2.2 x) ht)).trans_eq (by rw [← add_mul,eq,one_mul])

noncomputable def cappedMax (μ : Law α) (b : ℝ) (f : α → ℝ) : ℝ :=
  sSup {t | ∃ ν : Law α, Dominated ν μ (exp b) ∧ ν.ex f = t}

theorem cappedMax_attained (μ : Law α) (hb : 0 ≤ b) (f : α → ℝ) :
    ∃ ν : Law α, Dominated ν μ (exp b) ∧ ν.ex f = cappedMax μ b f ∧
      ∀ ρ, Dominated ρ μ (exp b) → ρ.ex f ≤ cappedMax μ b f := by
  let F := fun p : α → ℝ => ∑ x, p x * f x
  obtain ⟨p,hp,best⟩ := (lawPolytope_compact μ b).exists_isMaxOn
    (lawPolytope_nonempty μ hb) (show Continuous F by unfold F; fun_prop).continuousOn
  obtain ⟨ν,dom,eq⟩ := law_of_mem hp
  have maximal (ρ : Law α) (h : Dominated ρ μ (exp b)) : ρ.ex f ≤ ν.ex f := by
    rw [Law.ex_eq_sum_mass, Law.ex_eq_sum_mass, eq]
    exact best (mass_mem_iff.mpr h)
  have eq' : cappedMax μ b f = ν.ex f := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨ν,dom,rfl⟩,?_⟩
    rintro _ ⟨ρ,hρ,rfl⟩
    exact maximal _ hρ
  exact ⟨ν,dom,eq'.symm,fun ρ hρ => (maximal ρ hρ).trans_eq eq'.symm⟩

theorem le_cappedMax (hb : 0 ≤ b) (h : Dominated ν μ (exp b)) (f : α → ℝ) :
    ν.ex f ≤ cappedMax μ b f := by
  obtain ⟨_,_,_,best⟩ := cappedMax_attained μ hb f
  exact best ν h

theorem cappedMax_le (hb : 0 ≤ b) {f : α → ℝ}
    (h : ∀ ρ, Dominated ρ μ (exp b) → ρ.ex f ≤ c) : cappedMax μ b f ≤ c := by
  obtain ⟨ν,dom,eq,_⟩ := cappedMax_attained μ hb f
  exact eq.symm.trans_le (h _ dom)

theorem cappedMax_mono (hb : 0 ≤ b) (le : b ≤ c) (f : α → ℝ) :
    cappedMax μ b f ≤ cappedMax μ c f :=
  cappedMax_le hb fun _ dom =>
    le_cappedMax (hb.trans le) (dom.mono (exp_le_exp.mpr le)) f

theorem cappedMax_nonneg (hb : 0 ≤ b) {f : α → ℝ} (nn : ∀ x, 0 ≤ f x) :
    0 ≤ cappedMax μ b f :=
  (μ.ex_nonneg _ nn).trans (le_cappedMax hb ((Dominated.refl _).mono (one_le_exp hb)) _)

end BabaiDiameter
