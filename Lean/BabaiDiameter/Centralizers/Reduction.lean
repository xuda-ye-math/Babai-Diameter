import BabaiDiameter.Centralizers.Exclusion

/-! Reduction to two bounds for the centralizers of large classes only. -/
set_option autoImplicit false
namespace BabaiDiameter.Centralizers
open Matrix Real Natural ShortClass Motion
variable {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
  {k X : ℝ} {S : Finset G} {v : G → ℝ}

omit [IsSimpleGroup G] in
theorem sparse {A : Finset G} {r b : ℝ} (count : Estimate v r b)
    (sub : A ⊆ dispBall v r) (all : ∀ x ∈ A, x ≠ 1 → LargeClass x) : SparseCentralizers A b := by
  intro x hx nx
  obtain ⟨C,hc,h⟩ := count x (all x hx nx)
  exact ⟨C,hc,fun g hg => h g (sub hg)⟩

variable {F : ℝ} {d : ℕ} {M : G → Matrix (Fin d) (Fin d) ℂ}
variable (h : Critical k X S v)
include h

theorem first_small (fp : 1 ≤ F) (fit : 10^26*F ≤ k)
    (dim : (d:ℝ)*(k*log X) ≤ 300001*log (S.card:ℝ)*allowance X) :
    F * firstLoss X (log S.card) d < log S.card / 8 := by
  have s : Savings k X (10^10) F := ⟨h.regime,le_rfl,fp,by linarith only [fit]⟩
  have p := h.optimal.1.positive
  apply lt_of_le_of_lt (s.first p.le (Nat.cast_nonneg _) dim)
  exact div_lt_div_of_pos_left p (by norm_num) (by linarith only [h.regime.loglog_nonneg])

variable {H K V : Type*} [Group H] [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {p : H →* G} {ρ : H →* (V ≃ₗ[K] V)} (a : DenseCover p ρ)
include a

theorem reduction (huge : 10^460 ≤ k) (fp : 1 ≤ F) (fit : 10^26*F ≤ k)
    (short : ModelAt v k X (radiusScale k X^40) M)
    (dim : (d:ℝ)*(k*log X) ≤ 300001*log (S.card:ℝ)*allowance X)
    (first : FirstMovement M v k X →
      Estimate v (radiusScale k X^30) (F * firstLoss X (log S.card) d))
    (second : minCoeff M (dispBall v (radiusScale k X^10)) ≤ 1/(log X)^12 →
      Estimate v (radiusScale k X^8) (F * secondLoss X (log S.card) d)) :
    Counts M v k X (log S.card) gapMargin F := by
  have mv := a.movement h huge short dim
  have c := first mv
  have all := fun x hx nx => exclude a h ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (show 132 ≤ 460 by decide)).trans huge) (first_small h fp fit dim) c
    (x:=x) hx nx
  refine ⟨mv.gap,sparse c (disp_mono (pow_le_pow_right₀ h.radius_exceeds.le (by decide))) all,?_⟩
  intro hc
  refine sparse (second hc) (Finset.Subset.refl _) ?_
  exact fun x hx => all x (disp_mono (pow_le_pow_right₀ h.radius_exceeds.le (by decide)) hx)


end BabaiDiameter.Centralizers
