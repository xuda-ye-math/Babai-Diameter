import BabaiDiameter.OrbitSize.Large

/-! The cost of an accidental intersection of two small subspaces. -/
set_option autoImplicit false
namespace BabaiDiameter.OrbitSize
open Module Real
variable {H K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Group H] [Fintype H] {ρ : H →* (V ≃ₗ[K] V)}

def Collide (ρ : H →* (V ≃ₗ[K] V)) (U D : Submodule K V) (g : H) : Prop :=
  ∃ u : U, (u:V) ≠ 0 ∧ ∃ v : D, ρ g u = v.val

theorem finiteSpace (K V : Type*) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : Finite V :=
  Finite.of_injective (finBasis K V).equivFun (finBasis K V).equivFun.injective

theorem card (W : Submodule K V) [Fintype W] :
    (Fintype.card W:ℝ) = (Fintype.card K:ℝ)^finrank K W := by
  rw [Module.card_fintype (finBasis K W),Fintype.card_fin,Nat.cast_pow]

namespace Large
variable (a : Large ρ) {U D : Submodule K V}
include a

omit [FiniteDimensional K V] in
theorem factor {r : ℕ} (le : (r:ℝ) ≤ finrank K V/10^4) :
    (Fintype.card K:ℝ)^r * exp (-(finrank K V*log (Fintype.card K)/1000)) ≤ 1/10^8 := by
  let q := log (Fintype.card K)
  have lq : 1/2 ≤ q := Density.log_card_min
  have step := mul_le_mul_of_nonneg_right le (by linarith only [lq] : 0 ≤ q)
  have step' := mul_le_mul_of_nonneg_left lq (Nat.cast_nonneg (α:=ℝ) (finrank K V))
  have hi : r*q + -(finrank K V*q/1000) ≤ -(10^8:ℝ) := by
    linarith only [step,step',a.high]
  have eq : (Fintype.card K:ℝ)^r = exp (r*q) := by
    rw [exp_nat_mul,show exp q = _ from exp_log (Nat.cast_pos.mpr Fintype.card_pos)]
  rw [eq,← exp_add]
  apply (exp_le_exp.mpr hi).trans
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp ((10:ℝ)^8)])

theorem rare (le : (finrank K U:ℝ) + finrank K D ≤ finrank K V/10^4) :
    (unif H).pr (Collide ρ U D) ≤ 1/10^8 := by
  let : Fintype U := @Fintype.ofFinite _ (finiteSpace K U)
  let : Fintype D := @Fintype.ofFinite _ (finiteSpace K D)
  let p := exp (-(finrank K V*log (Fintype.card K)/1000))
  have one (u : U) :
      (unif H).pr (fun g => (u:V) ≠ 0 ∧ ∃ v : D, ρ g u = v.val) ≤ Fintype.card D*p := by
    by_cases hu : (u:V) = 0
    · simp only [hu,ne_eq,not_true_eq_false,false_and,Law.pr_false]
      unfold p
      positivity
    simp only [hu,ne_eq,not_false_eq_true,true_and]
    exact Law.pr_exists_le_card_mul_const _ (E:=fun v : D => fun g => ρ g u = v.val)
      (fun v => (atom ρ _ _).trans (a.flat hu))
  apply (Law.pr_exists_le_card_mul_const _ (E:=fun u : U => fun g =>
    (u:V) ≠ 0 ∧ ∃ v : D, ρ g u = v.val) one).trans
  rw [card U,card D,← mul_assoc,← pow_add]
  exact a.factor (by rwa [Nat.cast_add])

end Large
end BabaiDiameter.OrbitSize
