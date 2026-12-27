import BabaiDiameter.OrbitSize.Atom

/-! Large irreducible actions and their quantitative orbit property. -/
set_option autoImplicit false
namespace BabaiDiameter.OrbitSize
open Module Real
variable {H K V G : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Group H] [Fintype H] [Group G] [Fintype G]

structure Large (ρ : H →* (V ≃ₗ[K] V)) : Prop where
  irr : Irreducible ρ
  high : 10^12 ≤ (finrank K V:ℝ)
  size : ∀ v : V, v ≠ 0 →
    (finrank K V:ℝ)*log (Fintype.card K)/1000 ≤ log (orbit ρ v).card

variable {ρ : H →* (V ≃ₗ[K] V)} {p : H →* G} {v : V}

theorem of_order (irr : Irreducible ρ) (onto : Function.Surjective p)
    (ker : ρ.ker ≤ p.ker) (high : 10^12 ≤ (finrank K V:ℝ))
    (big : (finrank K V:ℝ)^2*log (Fintype.card K) ≤ 1000*log (Fintype.card G)) :
    Large ρ := by
  refine ⟨irr,high,fun v nv => ?_⟩
  have lo := log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_le.mpr (order irr onto ker nv))
  rw [Nat.cast_pow,log_pow] at lo
  apply le_of_mul_le_mul_left _ (show 0 < (finrank K V:ℝ) by linarith only [high])
  linarith only [lo,big]

namespace Large
variable (a : Large ρ)
include a

omit [FiniteDimensional K V] in
theorem flat (nv : v ≠ 0) :
    1/((orbit ρ v).card:ℝ) ≤ exp (-(finrank K V*log (Fintype.card K)/1000)) := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (exp_pos _)
    ((le_log_iff_exp_le (Nat.cast_pos.mpr (positive ρ v))).mp (a.size v nv))

theorem coefficient (nv : v ≠ 0) {ψ : V →ₗ[K] K} (np : ψ ≠ 0) :
    1/10^7 < (unif H).pr (fun g => ψ (ρ g v) ≠ 0) := by
  classical
  obtain ⟨m,le,e,inj⟩ := a.irr.coordinates np
  have mp : 0 < m := by
    by_contra! no
    apply nv
    apply inj
    funext i
    exact (Nat.not_lt_of_ge no (Nat.zero_le i.val |>.trans_lt i.isLt)).elim
  let : NeZero m := ⟨mp.ne'⟩
  let f : V → Fin m → K := fun x i => ψ (ρ (e i) x)
  let μ := law (fun h => f (ρ h v))
  have ok (y) : μ.mass y ≤ exp (-(Fintype.card (Fin m)*log (Fintype.card K)/1000)) := by
    apply ((encoded ρ v (f:=f) inj y).trans (a.flat nv)).trans
    rw [Fintype.card_fin]
    have lq : 0 ≤ log (Fintype.card K) := by linarith only [Density.log_card_min (K:=K)]
    gcongr
  obtain ⟨i,hi⟩ := Density.coordinate μ ok
  rw [← left (e i)]
  simp only [map_mul,mul_apply_eq_comp]
  exact hi

end Large
end BabaiDiameter.OrbitSize
