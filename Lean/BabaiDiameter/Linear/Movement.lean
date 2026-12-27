import BabaiDiameter.Linear.Cover
import BabaiDiameter.Escape.Critical

/-! Movement on a critical group from its natural cover alone. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace BabaiDiameter.Natural
open Module OrbitSize Real Matrix
variable {H K V G : Type*} [Group H] [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Group G] [Fintype G] [IsSimpleGroup G]
  {p : H →* G} {ρ : H →* (V ≃ₗ[K] V)}
  {k X : ℝ} {S : Finset G} {v : G → ℝ}
  {d : ℕ} {M : G → Matrix (Fin d) (Fin d) ℂ}

theorem Cover.movement (a : Cover p ρ) (h : Critical k X S v)
    (huge : 10^460 ≤ k) (short : ModelAt v k X (radiusScale k X^40) M)
    (dim : (d:ℝ)*(k*log X) ≤ 300001*log (S.card:ℝ)*allowance X) :
    FirstMovement M v k X := by
  let : Finite V := finiteSpace K V
  have inj : Function.Injective (fun x : H => fun v : V => ρ x v) := by
    intro x y he
    exact a.injective (LinearEquiv.ext fun v => congrFun he v)
  let : Fintype H := @Fintype.ofFinite _ (Finite.of_injective _ inj)
  obtain ⟨m,mp,le,σ,hs⟩ := a.faithful
  let : NeZero m := ⟨mp.ne'⟩
  have deg := a.degree
  rw [← Nat.card_eq_fintype_card] at deg
  refine h.matrix_movement σ hs ?_ (a.hit h.nonabelian) huge short dim
  rw [Fintype.card_fin]
  have lm : (m:ℝ) ≤ (finrank K V:ℝ)^2 := by exact_mod_cast le
  exact lm.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (deg.trans h.size) 2).trans
    (pow_le_pow_right₀ h.xpos (by decide)))

end BabaiDiameter.Natural
