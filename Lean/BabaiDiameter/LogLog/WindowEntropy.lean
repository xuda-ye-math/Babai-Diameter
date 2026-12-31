import BabaiDiameter.Walk.Tail
import BabaiDiameter.Walk.Occupation

/-! Entropy transfer from a local volume estimate. Inverse-volume weights
on the ball and inverse-order weights outside it charge the logarithm of
the ambient order only against the endpoint tail probability. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Window
open Real Finset Vtlean.NonVN

section
variable {G : Type} [Group G] [Fintype G] {σ τ : Law G} {a B M : ℝ}

theorem transfer_of_score (T : Tilt σ τ a B) {C : ℝ} (nn : 0 ≤ C)
    (score : τ.ex T.score - T.score 1 ≤ C) (p : 0 < M) (budget : T.total ≤ M)
    (symm : SymmetricLaw σ) (f w : G → ℝ)
    (h : ∀ g s, 0 < σ.mass s → (f (s*g) - f g)^2 ≤ w g) (nw : ∀ g, 0 ≤ w g) :
    (τ.ex f - f 1)^2 ≤ C * (M*(T.padded p budget).ex w) := by
  have bound := T.pairing_bound symm (fun g s => f (s*g) - f g) (by intros; simp)
  rw [T.balance] at bound
  apply bound.trans
  apply mul_le_mul score _ (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (T.edge_nonneg _ _) (sq_nonneg _)) nn
  apply le_trans _ (T.occupation_le p budget w nw)
  apply sum_le_sum
  intro g _
  apply le_trans _ (mul_le_mul_of_nonneg_right (T.row_le g) (nw g))
  rw [sum_mul]
  apply sum_le_sum
  intro s _
  rcases (T.edge_nonneg g s).eq_or_lt with z|hp
  · rw [← z,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h g s (T.letter hp)) hp.le

variable [DecidableEq G]

theorem score_change_on (T : Tilt σ τ a B) {D : Finset G} (ne : D.Nonempty) :
    τ.ex T.score - T.score 1 ≤ 2*B + log (D.card:ℝ) +
      log (Fintype.card G) * τ.pr (fun g => g ∉ D) + 1 := by
  let c := fun g => if g ∈ D then (D.card:ℝ)⁻¹ else (Fintype.card G:ℝ)⁻¹
  have dp : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have cp (g : G) : 0 < c g := by unfold c; split <;> positivity
  have total : ∑ g, c g ≤ 2 := by
    calc
      _ ≤ ∑ g, ((if g ∈ D then (D.card:ℝ)⁻¹ else 0) + (Fintype.card G:ℝ)⁻¹) := by
        apply sum_le_sum
        intro g _
        unfold c
        split
        · exact le_add_of_nonneg_right (by positivity)
        · rw [zero_add]
      _ = 2 := by
        rw [sum_add_distrib,sum_ite_mem _ _ (fun _ => (D.card:ℝ)⁻¹),univ_inter,
          sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
          mul_inv_cancel₀ dp.ne',mul_inv_cancel₀ (by positivity)]
        norm_num
  have nn : 0 ≤ log (D.card:ℝ) := log_nonneg (Nat.one_le_cast.mpr (card_pos.mpr ne))
  have u : τ.ex (fun g => T.score g - (2*B + log (D.card:ℝ) +
      log (Fintype.card G)*(if g ∉ D then 1 else 0))) ≤ ∑ g, (c g - τ.mass g) := by
    rw [Law.ex_eq_sum_mass]
    apply sum_le_sum
    intro g _
    rcases (τ.mass_nonneg g).eq_or_lt with z|p
    · rw [← z,zero_mul,sub_zero]
      exact (cp g).le
    apply le_trans _ (weighted_entropy_bound p.le (cp g))
    apply mul_le_mul_of_nonneg_left _ p.le
    by_cases h : g ∈ D
    · simp only [c,h,not_true_eq_false,ite_false,ite_true,mul_zero,add_zero,log_inv]
      linarith only [T.score_le p]
    · simp only [c,h,not_false_eq_true,ite_true,ite_false,mul_one,log_inv]
      linarith only [T.score_le p,nn]
  rw [Law.ex_sub,Law.ex_add,Law.ex_const,Law.ex_const_mul,sum_sub_distrib,Law.sum_mass] at u
  rw [Law.pr_eq]
  linarith only [u,total,T.score_origin]

end

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {A : Finset G} {k X B M : ℝ} {τ : Law G}

theorem score_change (reg : Regime k X) (adm : Admissible A)
    (vol : log ((ball A (walkScale k X * X^12)).card:ℝ) ≤ X)
    (ambient : log (Fintype.card G) ≤ exp X) (cap : B ≤ X^8)
    (T : Tilt (unifOn A ⟨1,adm.unit⟩) τ (2*walkScale k X) B) :
    τ.ex T.score - T.score 1 ≤ 2*B + X^2 := by
  have high : 4*X^8 ≤ X^12 := by
    have le : 4 ≤ X^4 := (by linarith only [reg.large] : 4 ≤ X).trans
      (le_self_pow₀ reg.xpos (by decide))
    exact (mul_le_mul_of_nonneg_right le (pow_nonneg reg.positive.le 8)).trans_eq
      (pow_add X 4 8).symm
  have tail : τ.pr (fun g => g ∉ ball A (walkScale k X * X^12)) ≤ exp (-X) := by
    apply (reference_tail reg adm (t:=X^12) T.cap).trans
    rw [exp_le_exp]
    linarith only [cap,high,le_self_pow₀ reg.xpos (by decide : (8:ℕ) ≠ 0)]
  have cost := mul_le_mul ambient tail (τ.pr_nonneg _) (exp_pos _).le
  rw [← exp_add,add_neg_cancel,exp_zero] at cost
  apply (score_change_on T ⟨1,one_ball A (walkScale k X * X^12)⟩).trans
  nlinarith only [cost,vol,reg.large]

theorem transfer (reg : Regime k X) (adm : Admissible A)
    (vol : log ((ball A (walkScale k X * X^12)).card:ℝ) ≤ X)
    (ambient : log (Fintype.card G) ≤ exp X) (cap : B ≤ X^8)
    (T : Tilt (unifOn A ⟨1,adm.unit⟩) τ (2*walkScale k X) B)
    (p : 0 < M) (budget : T.total ≤ M) (symm : SymmetricLaw (unifOn A ⟨1,adm.unit⟩))
    (hB : 0 ≤ B) (f w : G → ℝ)
    (h : ∀ g s, 0 < (unifOn A ⟨1,adm.unit⟩).mass s → (f (s*g)-f g)^2 ≤ w g)
    (nw : ∀ g, 0 ≤ w g) :
    (τ.ex f - f 1)^2 ≤ (2*B + X^2) * (M*(T.padded p budget).ex w) :=
  transfer_of_score T (by positivity) (score_change reg adm vol ambient cap T)
    p budget symm f w h nw

end BabaiDiameter.LogLog.Window
