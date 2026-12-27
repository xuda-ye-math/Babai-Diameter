import BabaiDiameter.Smoothing.Action

/-! Averaging the conjugation action. -/
set_option autoImplicit false
namespace BabaiDiameter.UnitaryAction
open Matrix Real Finset
open scoped ComplexOrder
variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  (U : UnitaryAction G I) (μ : Law G)

noncomputable def average (A : Matrix I I ℂ) := matMean μ (fun g => U.turn g A)

theorem average_hs (A B : Matrix I I ℂ) :
    hs (U.average μ A) B = μ.ex (fun g => hs (U.turn g A) B) :=
  hs_matMean _ _ _

theorem average_pos {A : Matrix I I ℂ} (p : A.PosSemidef) :
    (U.average μ A).PosSemidef :=
  matMean_pos _ fun _ => U.turn_pos _ p

theorem average_trace (A : Matrix I I ℂ) : (U.average μ A).trace.re = A.trace.re := by
  simp only [average,trace_matMean,turn_trace,Law.ex_const]

theorem average_sub (A B : Matrix I I ℂ) :
    U.average μ (A-B) = U.average μ A - U.average μ B := by
  simp only [average,turn_sub,matMean_sub]

theorem average_contraction (A : Matrix I I ℂ) :
    (U.average μ A).frobeniusNorm ≤ A.frobeniusNorm := by
  apply (norm_matMean μ (fun g => U.turn g A)).trans_eq
  simp only [turn_frob,Law.ex_const]

theorem average_dual (symm : SymmetricLaw μ) (A B : Matrix I I ℂ) :
    hs (U.average μ A) B = hs (U.average μ B) A := by
  rw [U.average_hs,U.average_hs,← symm.ex_inv (fun g => hs (U.turn g B) A)]
  exact μ.ex_congr fun g => (U.turn_dual _ _ _).trans (hs_comm _ _)

theorem average_dist (A : Matrix I I ℂ) :
    (U.average μ A - A).frobeniusNorm ^ 2 ≤ μ.ex (fun g => U.speed A g ^ 2) := by
  have le := sq_norm_matMean μ (fun g => U.turn g A - A)
  rw [matMean_sub,matMean_const] at le
  exact le

theorem speed_average (A : Matrix I I ℂ) (g : G) :
    U.speed (U.average μ A) g ^ 2 ≤ μ.ex (fun d => U.speed (U.turn d A) g ^ 2) := by
  have eq : U.turn g (U.average μ A) = matMean μ (fun d => U.turn g (U.turn d A)) := by
    apply hs_ext
    intro B
    rw [U.turn_dual,U.average_hs,hs_matMean]
    exact μ.ex_congr fun d => (U.turn_dual _ _ _).symm
  have le := sq_norm_matMean μ (fun d => U.turn g (U.turn d A) - U.turn d A)
  rw [matMean_sub,← eq] at le
  exact le

noncomputable def actionEnergy (A : Matrix I I ℂ) := μ.ex fun g => U.speed A g ^ 2

omit [Fintype G] in
theorem actionEnergy_nonneg (A : Matrix I I ℂ) : 0 ≤ U.actionEnergy μ A :=
  Law.ex_nonneg _ _ fun _ => sq_nonneg _

theorem actionEnergy_eq (A : Matrix I I ℂ) :
    U.actionEnergy μ A = 2 * (A.frobeniusNorm^2 - hs (U.average μ A) A) := by
  simp only [actionEnergy,speed_sq,Law.ex_const_mul,Law.ex_sub,Law.ex_const,U.average_hs]

theorem actionEnergy_turn {δ : Law G} (symm : SymmetricLaw δ) {C : ℝ}
    (dom : ConjugationBound δ μ C) (A : Matrix I I ℂ) :
    (δ.ex fun d => U.actionEnergy μ (U.turn d A)) ≤ C * U.actionEnergy μ A := by
  rw [← symm.ex_inv (fun d => U.actionEnergy μ (U.turn d A))]
  simp only [actionEnergy,U.speed_turn,inv_inv]
  exact dom (fun y => U.speed A y ^ 2) (fun y => sq_nonneg _)

theorem actionEnergy_average {δ : Law G} (symm : SymmetricLaw δ) {C : ℝ}
    (dom : ConjugationBound δ μ C) (A : Matrix I I ℂ) :
    U.actionEnergy μ (U.average δ A) ≤ C * U.actionEnergy μ A := by
  apply le_trans _ (U.actionEnergy_turn μ symm dom A)
  unfold actionEnergy
  rw [δ.ex_comm μ]
  exact μ.ex_mono (U.speed_average _ _)

end BabaiDiameter.UnitaryAction
