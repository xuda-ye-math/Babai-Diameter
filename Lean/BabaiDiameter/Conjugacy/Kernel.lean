import BabaiDiameter.Conjugacy.Difference

/-! A normalized kernel for finite sets, allowing any outer set for the translates. -/
set_option autoImplicit false
namespace BabaiDiameter.Conjugacy
open Finset Real
variable {G : Type*} [Group G]

structure Data (G : Type*) [Group G] where
  A : Finset G
  B : Finset G
  F : Finset G
  a : A.Nonempty
  b : B.Nonempty
  outer : ∀ u ∈ A, ∀ v ∈ A, ∀ g ∈ B, u * (v*g)⁻¹ ∈ F

namespace Data
variable (d : Data G)

noncomputable def ν := unifOn d.A d.a

noncomputable def M := (d.F.card:ℝ) / d.B.card

noncomputable def N (x : G) :=
  d.M * ∑ g ∈ d.B, (diffLaw d.ν).mass (g⁻¹*x*g)

theorem f : d.F.Nonempty := by
  obtain ⟨v,hv⟩ := d.a
  obtain ⟨g,hg⟩ := d.b
  exact ⟨_,d.outer v hv v hv g hg⟩

theorem M_pos : 0 < d.M := by
  have := card_pos.mpr d.b
  have := card_pos.mpr d.f
  unfold M
  positivity

theorem N_nonneg (x : G) : 0 ≤ d.N x :=
  mul_nonneg d.M_pos.le (sum_nonneg fun _ _ => Law.mass_nonneg _ _)

theorem N_inv (x : G) : d.N x⁻¹ = d.N x := by
  unfold N
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rw [show g⁻¹*x⁻¹*g = (g⁻¹*x*g)⁻¹ by group,diff_inv]

theorem N_diag : d.N 1 = (d.F.card:ℝ) / d.A.card := by
  have bp : 0 < (d.B.card:ℝ) := by exact_mod_cast card_pos.mpr d.b
  simp only [N,M,ν,mul_one,inv_mul_cancel,diff_unif_one,sum_const,nsmul_eq_mul]
  field_simp

theorem shift_in (v g : G) (hv : v ∈ d.A) (hg : g ∈ d.B) :
    (shifted d.ν (v*g)).support ⊆ d.F := by
  apply shifted_subset
  rw [ν,support_unifOn]
  exact fun u hu => d.outer u hu v hv g hg

end Data
end BabaiDiameter.Conjugacy
