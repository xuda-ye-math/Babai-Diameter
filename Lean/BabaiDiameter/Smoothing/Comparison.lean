import BabaiDiameter.Smoothing.Resolvent

/-! The two smoothing estimates from the variational principle. -/
set_option autoImplicit false
namespace BabaiDiameter.UnitaryAction
open Matrix Real
variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  (U : UnitaryAction G I) {μ δ : Law G} {a L D : ℝ} (ha : 1 < a)

theorem geometric_energy (symm : SymmetricLaw μ) (A : Matrix I I ℂ) :
    U.actionEnergy (geometric μ ha) A ≤ (a-1) * U.actionEnergy μ A := by
  let V := U.resolvent μ ha A
  have le : 0 ≤ U.functional μ a A A - U.functional μ a A V :=
    (sq_nonneg _).trans (U.minimum μ ha symm A A)
  rw [U.actionEnergy_eq (geometric μ ha),hs_comm]
  change 2 * (A.frobeniusNorm^2 - hs A V) ≤ _
  unfold functional at le
  rw [hs_self] at le
  have bal : hs A V = V.frobeniusNorm^2 + (a-1)/2 * U.actionEnergy μ V :=
    U.resolvent_balance μ ha A
  linarith only [le,bal]

theorem average_linear_term (symm : SymmetricLaw δ) (A V : Matrix I I ℂ) :
    hs A V - (δ.ex fun d => hs A (U.turn d V)) ≤
      (U.average δ A - A).frobeniusNorm * V.frobeniusNorm := by
  have eq : (δ.ex fun d => hs A (U.turn d V)) = hs (U.average δ A) V := by
    rw [U.average_dual δ symm,U.average_hs]
    exact δ.ex_congr fun d => hs_comm _ _
  rw [eq,← sub_hs,frobeniusNorm_sub_comm]
  exact hs_le _ _

theorem average_change (symm : SymmetricLaw μ) (rev : SymmetricLaw δ)
    (dom : ConjugationBound δ μ L) (hl : 1 ≤ L) (A : Matrix I I ℂ)
    (err : (U.average δ A - A).frobeniusNorm ≤ D) :
    let V := U.resolvent μ ha A
    U.actionEnergy δ V ≤ (L-1) * A.frobeniusNorm^2 + 2 * D * A.frobeniusNorm := by
  let V := U.resolvent μ ha A
  have p := (half_pos (sub_pos.mpr ha)).le
  have le : U.actionEnergy δ V ≤ δ.ex (fun d =>
      V.frobeniusNorm^2 + (a-1)/2 * U.actionEnergy μ (U.turn d V) - 2 * hs A (U.turn d V) -
      U.functional μ a A V) := by
    apply Law.ex_mono
    intro d
    have u := U.minimum μ ha symm A (U.turn d V)
    simp only [functional,U.turn_frob] at u ⊢
    exact u
  simp only [Law.ex_sub,Law.ex_add,Law.ex_const,Law.ex_const_mul] at le
  unfold functional at le
  have hh := mul_le_mul_of_nonneg_left (U.actionEnergy_turn μ rev dom V) p
  have l := mul_le_mul_of_nonneg_left (U.resolvent_energy μ ha A) (sub_nonneg.mpr hl)
  have pos := (frobeniusNorm_nonneg _).trans err
  have t := (U.average_linear_term rev A V).trans
    (mul_le_mul err (U.average_contraction (geometric μ ha) A) (frobeniusNorm_nonneg _) pos)
  change (L-1)*((a-1)/2 * U.actionEnergy μ V) ≤ _ at l
  dsimp only
  change U.actionEnergy δ V ≤ _
  linarith only [le,hh,l,t]

theorem double_distance (symm : SymmetricLaw μ) (rev : SymmetricLaw δ)
    (dom : ConjugationBound δ μ L) (hl : 1 ≤ L) (A : Matrix I I ℂ)
    (err : (U.average δ A - A).frobeniusNorm ≤ D) :
    let V := U.resolvent μ ha A
    (U.average δ V - V).frobeniusNorm^2 ≤
      (L-1) * A.frobeniusNorm^2 + 2 * D * A.frobeniusNorm :=
  (U.average_dist δ _).trans (U.average_change ha symm rev dom hl A err)

end BabaiDiameter.UnitaryAction
