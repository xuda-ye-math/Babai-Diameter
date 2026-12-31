import BabaiDiameter.LogLog.MovingChart
import BabaiDiameter.LogLog.MovingLift

/-! A short-word lower bound on the number of moved points rules out large
nonabelian simple sections. The scale varies with the permutation degree, while the
exponent needed to test the words depends only on the uniform estimates. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Subgroup

namespace Moving

theorem window {X : ℝ} (lo : 2 ≤ X) : log X^2 ≤ factorLimit X := by
  have p : 0 < log 2 := log_pos (by norm_num)
  have u : 1 ≤ log X / log 2 := (one_le_div p).mpr (log_le_log (by norm_num) lo)
  calc
    _ = (log 2 * (log X / log 2))^2 := by rw [mul_div_cancel₀ _ p.ne']
    _ = log 2^2 * (log X / log 2)^2 := mul_pow _ _ _
    _ ≤ log 2 * (log X / log 2)^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [log_two_lt_d9,p]) (sq_nonneg _)
    _ ≤ factorLimit X := by
      unfold factorLimit
      rw [← rpow_natCast (log X / log 2) 2]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le u (by norm_num)) p.le

theorem parameters {d C : ℝ} {N : ℕ} (one : 1 ≤ d) (low : 40 ≤ N) (le : C ≤ N) :
    10^10 ≤ (2*d)^N ∧ d ≤ (2*d)^N ∧ 2 ≤ log ((2*d)^N) ∧
    d^2 ≤ (2*d)^N ∧ C*log (2*d)^2 ≤ factorLimit ((2*d)^N) := by
  have base : 2 ≤ 2*d := by linarith only [one]
  have big : 10^10 ≤ (2*d)^N :=
    ((by norm_num : (10:ℝ)^10 ≤ 2^40).trans (pow_le_pow_left₀ (by norm_num) base _)).trans
      (pow_le_pow_right₀ (by linarith only [base]) low)
  have thick : d^2 ≤ (2*d)^N :=
    (pow_le_pow_left₀ (zero_le_one.trans one) (by linarith only [one] : d ≤ 2*d) 2).trans
      (pow_le_pow_right₀ (by linarith only [base]) (by omega))
  have dn := (le_self_pow₀ one (by decide : 2 ≠ 0)).trans thick
  have n : (40:ℝ) ≤ N := by exact_mod_cast low
  refine ⟨big,dn,?_,thick,?_⟩
  · rw [log_pow]
    have loglo := log_two_gt_d9.le.trans (log_le_log (by norm_num) base)
    linarith only [mul_le_mul n loglo (by norm_num) (Nat.cast_nonneg _)]
  · apply le_trans _ (window (by linarith only [big]))
    rw [log_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [n,le]) (sq_nonneg _)

theorem order {I L : Type} [Fintype I] [Group L] [Finite L]
    (p : L →* Equiv.Perm I) (inj : Function.Injective p) :
    log (Nat.card L) ≤ (Fintype.card I:ℝ)^2 := by
  have c := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α:=I)] at c
  apply (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr c)).trans
  apply (Expenses.factorial _).trans
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [log_le_sub_one_of_pos (by positivity : (0:ℝ) < Fintype.card I+1)]

theorem room {s : Scales} {d : ℝ} {n : ℕ} (one : 1 ≤ d)
    (dim : log (2*d) ≤ s.q^2*s.W) (price : (n:ℝ) ≤ s.q) : (2*d)^n ≤ s.P := by
  rw [← log_le_log_iff (by positivity) s.Pp,log_pow]
  calc
    _ ≤ s.q*(s.q^2*s.W) :=
      mul_le_mul price dim (log_nonneg (by linarith only [one])) s.qp.le
    _ = s.q^3*s.W := by ring
    _ ≤ s.q^6*s.W :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s.q1 (by decide)) s.Wp.le
    _ ≤ s.q^6*s.W*s.ℓ :=
      le_mul_of_one_le_right (mul_nonneg (pow_nonneg s.qp.le _) s.Wp.le) s.ℓ1
    _ ≤ _ := s.Plo

end Moving

theorem moving_points (e : Estimates) :
    ∃ k : ℕ, ∀ {s : Scales}, (k:ℝ) ≤ s.q →
      ∀ {I L : Type} [Fintype I] [Nonempty I] [Group L] [Finite L]
        (p : L →* Equiv.Perm I), Function.Injective p →
        log (2*(Fintype.card I:ℝ)) ≤ s.q^2*s.W →
      ∀ (V : BallSystem L) (S : Finset L), S ⊆ V.sets 1 →
        Subgroup.closure (S:Set L) = ⊤ →
        (∀ g ∈ V.sets s.P, g ≠ 1 →
          (Fintype.card I:ℝ) ≤ 8*↑(Nat.card {i:I // p g i ≠ i})) →
        Small s.B (⊤ : Subgroup L) := by
  classical
  obtain ⟨n,lift⟩ := Moving.lift e
  let N := max 40 ⌈e.C⌉₊
  let K := N*(n+10^7*200)
  refine ⟨max N (max e.b K),?_⟩
  intro s high I L _ _ _ _ p inj dim V S short gen move
  have cn := (Nat.le_ceil e.C).trans (Nat.cast_le.mpr (le_max_right 40 _))
  have ec := cn.trans ((Nat.cast_le.mpr (le_max_left N (max e.b K))).trans high)
  have eb := (Nat.cast_le.mpr (le_max_of_le_right (le_max_left e.b K))).trans high
  have price := (Nat.cast_le.mpr (le_max_of_le_right (le_max_right e.b K))).trans high
  let X := (2*(Fintype.card I:ℝ))^N
  let Y := X^(10^7:ℕ)
  have one : 1 ≤ (Fintype.card I:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  obtain ⟨large,d,logX,square,window⟩ := Moving.parameters one (le_max_left 40 _) cn
  have two : 2 ≤ X := by linarith only [large]
  have xp : 1 ≤ X := by linarith only [two]
  have le : X ≤ Y := le_self_pow₀ xp (by decide)
  have vol : log (Nat.card L) ≤ X := (Moving.order p inj).trans square
  have cost : (4:ℝ)^Length.total (log (Nat.card L)) ≤ Y :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
      (Length.total_mono (Layers.card_log _) vol)).trans (Length.polynomial xp logX)
  have room : X^n * Y^200 ≤ s.P := by
    unfold Y
    rw [← pow_mul X (10^7) 200,← pow_add]
    unfold X
    rw [← pow_mul]
    exact Moving.room one dim price
  obtain ⟨M,chart,gap⟩ := Moving.model (V:=V) (r:=X^n) p inj (by positivity)
    (large.trans le) (d.trans le) (fun g h => move g (V.mono room h))
  let : MulAction L I := MulAction.compHom I p
  let : FaithfulSMul L I := ⟨fun h => inj (Equiv.Perm.ext h)⟩
  obtain ⟨R,nR,sol,red⟩ := Socle.radical L
  let φ := QuotientGroup.mk' R
  have onto : Function.Surjective φ := QuotientGroup.mk'_surjective R
  have : Group.IsSolvable φ.ker := (QuotientGroup.ker_mk' R).symm ▸ sol
  have lifts := lift I two window ⟨vol,zero_le_one,short,gen⟩ φ onto red
  have dg : (Fintype.card I:ℝ) ≤ 10^5 * max 2 ((Fintype.card I:ℝ)/8) := by
    linarith only [one,le_max_right 2 ((Fintype.card I:ℝ)/8)]
  have sm := (radical_small e ec eb chart (vol.trans le) gap φ onto red lifts cost dg dim).2
  apply small_extension φ
  · rwa [map_top_of_surjective _ onto]
  · rw [top_inf_eq]
    exact small_solvable _ _

end BabaiDiameter.LogLog
