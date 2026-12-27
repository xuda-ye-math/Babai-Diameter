import BabaiDiameter.Conjugacy.Fibers

/-! An exact double count choosing a common right translate after a test is specified. -/
set_option autoImplicit false
namespace BabaiDiameter.Conjugacy
open Finset Real
variable {G : Type*} [Group G] {B E J : Finset G} {x : G} {c : ℝ}

theorem count_shifts [DecidableEq G]
    (inside : ∀ g ∈ B, ∀ v ∈ E, g⁻¹*v ∈ J) (f : G → ℝ) :
    ∑ k ∈ J, ∑ g ∈ B with g*k ∈ E, f g = (E.card:ℝ) * ∑ g ∈ B, f g := by
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun g hg => ?_
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  have eq : (J.filter fun k => g*k ∈ E).card = E.card :=
    card_bij (fun k _ => g*k) (fun _ hk => (mem_filter.mp hk).2)
      (fun _ _ _ _ e => mul_left_cancel e)
      (fun v hv => ⟨g⁻¹*v,mem_filter.mpr ⟨inside g hg v hv,by simpa⟩,mul_inv_cancel_left _ _⟩)
  rw [eq]

def Hit (E : Finset G) (x y : G) : Prop := ∃ u ∈ E, u⁻¹*x*u = y

theorem Central.pick (h : Central B x c)
    (inside : ∀ g ∈ B, ∀ v ∈ E, g⁻¹*v ∈ J) (j : J.Nonempty) (μ : Law G) :
    ∃ k ∈ J, (E.card:ℝ) * ∑ g ∈ B, μ.mass (g⁻¹*x*g) ≤
      J.card * (c * μ.pr (fun y => Hit E x (k⁻¹*y*k))) := by
  classical
  let f := fun g : G => μ.mass (g⁻¹*x*g)
  let T := fun k => B.filter fun g => g*k ∈ E
  obtain ⟨k,hk,best⟩ := exists_max_image J (fun k => ∑ g ∈ T k, f g) j
  refine ⟨k,hk,?_⟩
  rw [← count_shifts inside]
  refine le_trans (sum_le_sum best) ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply h.mass (filter_subset _ _) μ (fun y => Hit E x (k⁻¹*y*k))
  intro u hu
  exact ⟨u*k,(mem_filter.mp hu).2,by group⟩

theorem Data.pick (d : Data G) (h : Central d.B x c) (test : 1/2 ≤ d.N x)
    (inside : ∀ g ∈ d.B, ∀ v ∈ E, g⁻¹*v ∈ J) (j : J.Nonempty) :
    ∃ k ∈ J, (E.card:ℝ) ≤ 2*d.M*J.card*c *
      (d.ν.prod d.ν).pr (fun a => Hit E x ((a.1*k)⁻¹*(a.2*k))) := by
  obtain ⟨k,hk,best⟩ := h.pick inside j (diffLaw d.ν)
  refine ⟨k,hk,?_⟩
  have eq : (diffLaw d.ν).pr (fun y => Hit E x (k⁻¹*y*k)) =
      (d.ν.prod d.ν).pr (fun a => Hit E x ((a.1*k)⁻¹*(a.2*k))) := by
    rw [diffLaw,Law.pr_map]
    exact Law.pr_congr _ fun a => by rw [show (a.1*k)⁻¹*(a.2*k) = k⁻¹*(a.1⁻¹*a.2)*k by group]
  rw [eq] at best
  unfold N at test
  linarith only [mul_le_mul_of_nonneg_left best d.M_pos.le,
    mul_le_mul_of_nonneg_left test (Nat.cast_nonneg (α := ℝ) E.card)]

end BabaiDiameter.Conjugacy
