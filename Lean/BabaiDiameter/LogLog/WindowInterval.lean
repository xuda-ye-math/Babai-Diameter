import BabaiDiameter.LogLog.WindowEndpoints

/-! An interval common to all the rows between two successive resets. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Window
open Matrix Real Vtlean.NonVN
open scoped commutatorElement
variable {G : Type} [Group G] [Fintype G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r : ℕ}

variable (reg : Regime k X)
include reg

theorem parameter_small : 10000 * (k * log X) ≤ X := by
  have h := pow_div_factorial_le_exp (log X) reg.log_pos.le 3
  rw [exp_log reg.positive] at h
  norm_num [Nat.factorial] at h
  linarith only [h,mul_le_mul_of_nonneg_right reg.big.le reg.log_pos.le,
    mul_le_mul_of_nonneg_right reg.log_high (sq_nonneg (log X)),sq_nonneg (log X)]

theorem chain_len : (commutatorDepth k X:ℝ) ≤ X := by
  have h := log_le_log (by positivity) reg.commutator_upper
  rw [log_pow,radiusScale,log_exp,show (4:ℝ)=2^2 by norm_num,log_pow,Nat.cast_ofNat] at h
  linarith only [h,parameter_small reg,reg.parameter_positive,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (commutatorDepth k X)),
    Nat.cast_nonneg (α:=ℝ) (commutatorDepth k X)]

theorem scale_chain {i : ℕ} (hi : i ≤ commutatorDepth k X) :
    (16:ℝ)^i ≤ radiusScale k X ^ 2 := by
  rw [show (16:ℝ)=4^2 by norm_num,← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hi).trans reg.commutator_upper) _

variable (adm : Admissible A) (small : (A.card:ℝ) ≤ 20*X) (f g : ℕ → G)
  (step : ∀ m < commutatorDepth k X, g m ∈ ball A (⌈2*X⌉₊:ℝ) ∧
    f (m+1) = ⁅f m,g m*f m*(g m)⁻¹⁆)
include small step

theorem chain_energy (v z : G → ℝ) (b : ℝ) (bp : 0 ≤ b) {i l : ℕ}
    (hl : i+l ≤ commutatorDepth k X) :
    energy v (referenceLaw reg adm) (f (i+l)) b z ≤
      16^l * energy v (referenceLaw reg adm) (f i) (b + l*X^2) z := by
  induction l generalizing b with
  | zero => simp
  | succ l ih =>
    obtain ⟨len,eq⟩ := step (i+l) (by omega)
    have tr := (reference_translation reg adm small len).1
    rw [Nat.add_succ,eq]
    have h := energy_commutator bp (le_add_of_nonneg_right (sq_nonneg X)) v z (f (i+l)) (g (i+l))
      (by rw [add_sub_cancel_left]; exact tr)
    apply h.trans
    rw [pow_succ' (16:ℝ) l,mul_assoc,Nat.cast_succ,show b+(l+1)*X^2 = b+X^2+l*X^2 by ring]
    exact mul_le_mul_of_nonneg_left (ih _ (add_nonneg bp (sq_nonneg X)) (by omega)) (by norm_num)

theorem segment_bounds (off : 0 ≤ R ∧ R ≤ X^7)
    {B : ℝ} (base : energy v (referenceLaw reg adm) (f 0) (R+X^5) 0 = B)
    (stable : B / radiusScale k X ^ 1000 ≤
      singleEnergy v (referenceLaw reg adm) (f (commutatorDepth k X)) R (2/X))
    {i j : ℕ} (hi : i ≤ commutatorDepth k X) (hj : j ≤ rows X + 1) :
    let E := singleEnergy v (referenceLaw reg adm) (f i) (cap X R j) (width X j)
    B / radiusScale k X ^ 1002 ≤ E ∧ 17*E ≤ radiusScale k X ^ 3 * B := by
  have xp := reg.positive
  let Q := radiusScale k X
  have qp : 0 < Q := exp_pos _
  have q : 17 ≤ Q := by unfold Q; linarith only [reg.scale_large]
  have hp := off.1
  have hB : 0 ≤ B := base ▸ energy_nonneg _ _ _ (by positivity) _
  have s : 0 ≤ cap X R j := by unfold cap; positivity
  obtain ⟨low,up⟩ := center_bounds reg hj
  have p := (by positivity : 0 ≤ 1/X).trans low
  have d {l : ℕ} (hl : l ≤ commutatorDepth k X) : (l:ℝ)*X^2 ≤ X^3 := by
    rw [pow_succ' X 2]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hl).trans (chain_len reg)) (sq_nonneg _)
  have mn := single_energy_min v (referenceLaw reg adm) (f i) s p
  constructor
  · obtain ⟨z,hz,eq⟩ := mn.1
    let l := commutatorDepth k X - i
    have le : i+l = commutatorDepth k X := by unfold l; omega
    have hd : l ≤ commutatorDepth k X := by omega
    have b : R+l*X^2 ≤ cap X R j := by
      unfold cap
      linarith only [d hd,pow_nonneg xp.le 3,mul_nonneg (Nat.cast_nonneg j) (pow_nonneg xp.le 3)]
    have h := chain_energy reg adm small f g step v z R hp le.le
    rw [le] at h
    have u := (single_energy_min v (referenceLaw reg adm) (f (commutatorDepth k X)) hp (by positivity : 0 ≤ 2/X)).2 z (centers_mono up hz)
    have c := (stable.trans u).trans h
    have t := mul_le_mul (scale_chain reg hd) (energy_mono v (referenceLaw reg adm)
      (f i) (by positivity : 0 ≤ R+l*X^2) b z) (energy_nonneg _ _ _ (by positivity) _) (sq_nonneg _)
    have e := c.trans t
    rw [eq] at e
    rw [show radiusScale k X ^ 1002 = Q^1000 * Q^2 by rw [← pow_add],← div_div]
    exact (div_le_iff₀ (pow_pos qp 2)).mpr (by rw [mul_comm]; exact e)

  · have b : cap X R j + i*X^2 ≤ R+X^5 := by
      unfold cap
      linarith only [d hi,mul_le_mul_of_nonneg_right (index reg hj) (pow_nonneg xp.le 3),
        mul_le_mul_of_nonneg_right (by linarith [reg.large] : 4 ≤ X) (pow_nonneg xp.le 4),
        pow_le_pow_right₀ reg.xpos (by decide : 3 ≤ 4),pow_nonneg xp.le 4]
    have h := chain_energy reg adm small f g step v 0 (cap X R j) s (i:=0) (l:=i) (by simpa)
    rw [Nat.zero_add] at h
    have inc := (energy_mono v (referenceLaw reg adm) (f 0)
      (by positivity : 0 ≤ cap X R j + i*X^2) b 0).trans_eq base
    have small₀ := (mn.2 _ (centers_zero v p)).trans (h.trans (mul_le_mul
      (scale_chain reg hi) inc (energy_nonneg _ _ _ (by positivity) _) (sq_nonneg _)))
    exact (mul_le_mul q small₀ ((energy_nonneg _ _ _ s _).trans_eq mn.1.choose_spec.2)
      qp.le).trans_eq (by unfold Q; ring)

end BabaiDiameter.LogLog.Window
