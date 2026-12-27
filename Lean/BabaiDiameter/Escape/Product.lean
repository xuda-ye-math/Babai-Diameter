import BabaiDiameter.Escape.Span

/-! Products of linear tests on one common list of coordinates. -/
set_option autoImplicit false
namespace BabaiDiameter.Escape
open Module Submodule Finset
variable {G K I J : Type*} [Field K] [Fintype I] [Fintype J]

def monomial (v : I → G → K) (p : J → I) (g : G) := ∏ i, v (p i) g

theorem product_span (v : I → G → K) (c : J → I → K) (f : G → K)
    (eq : ∀ g, f g = ∏ j, ∑ i, c j i * v i g) :
    f ∈ span K (Set.range (monomial (J:=J) v)) := by
  classical
  have repr : f = ∑ p : J → I, (∏ j, c j (p j)) • monomial v p := by
    funext g
    rw [eq,Fintype.prod_sum (fun j i => c j i * v i g)]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,monomial]
    refine sum_congr rfl fun p _ => ?_
    rw [prod_mul_distrib]
  rw [repr]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
    (subset_span (Set.mem_range_self p))

variable [Group G] [Finite G]

theorem short_tests (V : BallSystem G) {t : ℝ} (tp : 0 ≤ t)
    (gen : Subgroup.closure (V.sets t : Set G) = ⊤)
    (v : I → G → K) (f : J → G → K)
    (linear : ∀ g j, ∃ c : I → K, ∀ h, f j (g*h) = ∑ i, c i * v i h)
    {g : G} (good : ∀ j, f j g ≠ 0) :
    ∃ h ∈ V.sets ((Fintype.card I:ℝ)^Fintype.card J * t), ∀ j, f j h ≠ 0 := by
  classical
  let P := fun h => ∏ j, f j h
  have ok : P g ≠ 0 := prod_ne_zero_iff.mpr fun j _ => good j
  have bound (x : G) : shift x P ∈ span K (Set.range (monomial (J:=J) v)) := by
    choose c hc using linear x
    apply product_span v c
    intro h
    exact prod_congr rfl fun j _ => hc j h
  obtain ⟨h,hh,ne⟩ := short V tp gen _ P bound ok
  rw [Fintype.card_fun,Nat.cast_pow] at hh
  exact ⟨h,hh,fun j => prod_ne_zero_iff.mp ne j (mem_univ j)⟩

end BabaiDiameter.Escape
