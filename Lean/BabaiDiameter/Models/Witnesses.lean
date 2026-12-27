import BabaiDiameter.Models.Alphabet
import BabaiDiameter.Models.Tests
import BabaiDiameter.Models.Budgets

/-! Common witnesses for failure of separation, including the case of
an empty family of admissible projections. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Vtlean.NonVN Real
open scoped Matrix.Norms.L2Operator commutatorElement
variable {G : Type*} [Group G] {I : Type*} [Fintype I] [DecidableEq I]
  {A S : Finset G} {U : UnitaryAction G I} {ι : Type*} {E : ι → Matrix I I ℂ}
  {k X Q R : ℝ} {j s : ℕ} {V : BallSystem G}

theorem MergeData.common [Finite G] (bounds : WitnessBounds X Q s j)
    (size : log (Nat.card G) ≤ X)
    (h : MergeData A U E ⌈2*X⌉₊ (Q^2) (1/Q^4))
    (letter : ∃ x ∈ A, x ≠ 1)
    (failure : ∀ i, ∃ x ∈ ball A (⌈4*X⌉₊ : ℝ), x ≠ 1 ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ‖E i * U.shift x z * E i‖ ≤ 1/10000) :
    ∃ f g : ℕ → G,
      (∀ m < j, g m ∈ ball A (⌈2*X⌉₊ : ℝ) ∧ f (m+1) = ⁅f m,g m * f m * (g m)⁻¹⁆) ∧
      ∀ m ≤ j, f m ∈ ball A (Q^2) ∧ f m ≠ 1 ∧ ∀ i, U.motion (E i) (f m) ≤ 2/Q := by
  classical
  let H : ℝ := ⌈2*X⌉₊
  let B : ℝ := ⌈4*X⌉₊
  let B₁ := mergeRadius H B s
  let B₂ := mergeRadius H B₁ s
  have hp : 0 ≤ H := h.hp
  have bp : 0 ≤ B := Nat.cast_nonneg _
  have bp₁ : 0 ≤ B₁ := mergeRadius_pos hp bp _
  have bp₂ : 0 ≤ B₂ := mergeRadius_pos hp bp₁ _
  have le (r : ℝ) (rp : 0 ≤ r) (d : ℕ) : r ≤ mergeRadius H r d :=
    (by simp [mergeRadius] : r ≤ mergeRadius H r 0).trans (mergeRadius_mono hp rp (Nat.zero_le d))
  have cap₂ : B₂ ≤ Q^2 := (le _ bp₂ j).trans bounds.fit
  have cap₁ : B₁ ≤ Q^2 := (le _ bp₁ s).trans cap₂
  have qp : 0 < Q := by linarith [bounds.qp]
  obtain ⟨T,num,test⟩ := determining_tests (ball A (Q^2) : Set G) (fun i => U.motion (E i))
    (fun _ => U.motion_one _) (fun _ => U.motion_mul _) (fun _ => U.motion_inv _)
    (order_lt_binary bounds.xp size) (by positivity : 0 ≤ 1 / Q^2) bounds.gap
  have start (i : ι) : ∃ x ∈ ball A B₁, x ≠ 1 ∧ U.motion (E i) x ≤ 1/Q^3 := by
    obtain ⟨x,hw,nx,z,hz,init⟩ := failure i
    have ls : 1/Q^4 ≤ 1/384 := one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num : (384:ℝ) ≤ 100^4) (pow_le_pow_left₀ (by norm_num) bounds.qp 4))
    obtain ⟨d,eq⟩ := Nat.exists_eq_succ_of_ne_zero bounds.depth.ne'
    rw [Nat.succ_eq_add_one] at eq
    have fit : mergeRadius H B (d+1) ≤ Q^2 := by rw [← eq]; exact cap₁
    obtain ⟨y,word,ny,sm⟩ := h.improve bp fit ls i hw nx hz init
    rw [← eq] at word sm
    exact ⟨y,word,ny,sm.trans bounds.shrink⟩
  have joined : ∃ x ∈ ball A B₂, x ≠ 1 ∧ ∀ i ∈ T, U.motion (E i) x ≤ 1/Q^2 := by
    rcases T.eq_empty_or_nonempty with empty|ne
    · obtain ⟨x,hx,nx⟩ := letter
      have one : 1 ≤ B := by
        have : 0 < ⌈4*X⌉₊ := Nat.ceil_pos.mpr (by linarith [bounds.xp])
        unfold B
        exact_mod_cast (show 1 ≤ ⌈4*X⌉₊ from this)
      exact ⟨x,subset_ball (one.trans ((le _ bp s).trans (le _ bp₁ s))) hx,nx,by simp [empty]⟩
    obtain ⟨x,hw,nx,sm⟩ := h.balanced bp₁ (by positivity : 0 ≤ 1/Q^3) cap₂ T ne
      (num.le.trans bounds.card) (fun i _ => start i)
    exact ⟨x,hw,nx,fun i hi => (sm i hi).trans bounds.merge⟩
  obtain ⟨x,hw,nx,sm⟩ := joined
  have stable : 2 * (2/Q)^2 + 24 * (1/Q^4) ≤ 2/Q := by
    field_simp
    nlinarith only [bounds.qp,sq_nonneg (Q-100),mul_le_mul_of_nonneg_right bounds.qp (sq_nonneg Q)]
  obtain ⟨f,g,_,recurrence,est⟩ := h.chain bp₂ bounds.fit stable hw nx
    (fun i => (test x (ball_mono cap₂ hw) sm i).trans (by gcongr; norm_num))
  exact ⟨f,g,recurrence,est⟩

theorem Auxiliary.common_witnesses [Finite G] [IsSimpleGroup G]
    (aux : Auxiliary V S R X A) (reg : Regime k X)
    (na : ¬ IsMulCommutative G) (size : log (Nat.card G) ≤ X)
    (idem : ∀ i, E i * E i = E i) (contractive : ∀ i, ‖E i‖ ≤ 1)
    (leak : ∀ i, ∀ x ∈ V.sets R, U.leak (E i) x ≤ 1 / radiusScale k X^6)
    (failure : ∀ i, ∃ x ∈ V.sets R, x ≠ 1 ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ‖E i * U.shift x z * E i‖ ≤ 1/10000) :
    ∃ f g : ℕ → G,
      (∀ m < commutatorDepth k X, g m ∈ ball A (⌈2*X⌉₊ : ℝ) ∧ f (m+1) = ⁅f m,g m * f m * (g m)⁻¹⁆) ∧
      ∀ m ≤ commutatorDepth k X, f m ∈ ball A (radiusScale k X^2) ∧ f m ≠ 1 ∧
        ∀ i, U.motion (E i) (f m) ≤ 2 / radiusScale k X := by
  have qp : 0 < radiusScale k X := exp_pos _
  have xp := reg.positive
  have fit : (⌈2*X⌉₊:ℝ) ≤ radiusScale k X^2 := by
    have le := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*X)
    have q := reg.dominates_fixed (show 1 ≤ 10^20 by norm_num)
    rw [pow_one] at q
    nlinarith [reg.large]
  have many : 1 < A.card := by
    have cp : (0:ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,aux.admissible.unit⟩)
    have hi := (lt_log_iff_exp_lt cp).mp aux.admissible.positive
    rw [exp_zero] at hi
    exact_mod_cast hi
  have almost (i : ι) (x : G) (hw : x ∈ ball A (radiusScale k X^2)) :
      U.leak (E i) x ≤ 1/radiusScale k X^4 := by
    apply (U.leak_word _ (sq_nonneg _) (by positivity : 0 ≤ 1/radiusScale k X^6)
      (fun y hy => leak i y (aux.sub hy)) hw).trans
    exact le_of_eq (by field_simp)
  have merge : MergeData A U E ⌈2*X⌉₊ (radiusScale k X^2) (1/radiusScale k X^4) :=
    ⟨Nat.cast_nonneg _,fit,by positivity, fun _ _ nx ny =>
      short_noncommuting_conjugate na aux.admissible.generates size nx ny,idem,contractive,almost⟩
  apply merge.common reg.witness_bounds size (Finset.exists_mem_ne many 1)
  intro i
  obtain ⟨x,hx,nx,close⟩ := failure i
  exact ⟨x,aux.covers hx,nx,close⟩

end BabaiDiameter
