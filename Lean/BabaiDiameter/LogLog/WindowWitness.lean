import BabaiDiameter.LogLog.WindowWitnessMerge
import BabaiDiameter.LogLog.WindowWitnessTests
import BabaiDiameter.Models.Window

/-! A local witness for failure of separation and its commutator segment.
The initial projection test can use a larger alphabet than the later
segments. All conjugator calls involve two words of length at most Q². -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Window
open Matrix Real Vtlean.NonVN
open scoped Matrix.Norms.L2Operator commutatorElement

noncomputable def startRadius (X : ℝ) : ℝ :=
  mergeRadius ⌈2*X⌉₊ (mergeRadius ⌈2*X⌉₊ (⌈4*X⌉₊:ℝ) (witnessDepth X)) (witnessDepth X)

variable {k X : ℝ}

theorem radius_growth {H R : ℝ} (hp : 0 ≤ H) (rp : 0 ≤ R) (j : ℕ) :
    R ≤ mergeRadius H R j :=
  (by simp [mergeRadius] : R ≤ mergeRadius H R 0).trans (mergeRadius_mono hp rp (Nat.zero_le j))

theorem start_letter (reg : Regime k X) : 1 ≤ startRadius X := by
  have one : 1 ≤ (⌈4*X⌉₊:ℝ) :=
    (by linarith only [reg.xpos] : 1 ≤ 4*X).trans (Nat.le_ceil _)
  have hp := Nat.cast_nonneg (α:=ℝ) ⌈2*X⌉₊
  have first := one.trans (radius_growth hp (zero_le_one.trans one) (witnessDepth X))
  exact first.trans (radius_growth hp (zero_le_one.trans first) _)

theorem start_fits (reg : Regime k X) : startRadius X ≤ radiusScale k X^2 :=
  (radius_growth (Nat.cast_nonneg (α:=ℝ) ⌈2*X⌉₊) (zero_le_one.trans (start_letter reg))
    (commutatorDepth k X)).trans reg.witness_bounds.fit

variable {G : Type} [Group G] {A : Finset G}

theorem LocalMerge.common {I : Type} [Fintype I] [DecidableEq I] {U : UnitaryAction G I}
    {ι : Type*} {E : ι → Matrix I I ℂ} (reg : Regime k X)
    (h : LocalMerge A U E ⌈2*X⌉₊ (radiusScale k X^2) (1/radiusScale k X^4))
    (vol : log ((ball A (radiusScale k X^3)).card:ℝ) ≤ X)
    (letter : ∃ x ∈ A, x ≠ 1)
    (failure : ∀ i, ∃ x ∈ ball A (⌈4*X⌉₊ : ℝ), x ≠ 1 ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ‖E i * U.shift x z * E i‖ ≤ 1/10000) :
    ∃ x ∈ ball A (startRadius X), x ≠ 1 ∧ ∀ i, U.motion (E i) x ≤ 2/radiusScale k X := by
  classical
  let Q := radiusScale k X
  let H : ℝ := ⌈2*X⌉₊
  let B : ℝ := ⌈4*X⌉₊
  let R := mergeRadius H B (witnessDepth X)
  have bounds := reg.witness_bounds
  have bp : 0 ≤ B := Nat.cast_nonneg _
  have rp : 0 ≤ R := mergeRadius_pos h.hp bp _
  have fit : R ≤ Q^2 := (radius_growth h.hp rp (witnessDepth X)).trans (start_fits reg)
  have qp : 0 < Q := exp_pos _
  obtain ⟨T,num,test⟩ := determining_tests (fun i => U.motion (E i))
    (fun _ => U.motion_one _) (fun _ => U.motion_mul _) (fun _ => U.motion_inv _)
    (sq_nonneg _) (test_count reg vol) (by positivity : 0 ≤ 1/Q^2) bounds.gap
  have start (i : ι) : ∃ x ∈ ball A R, x ≠ 1 ∧ U.motion (E i) x ≤ 1/Q^3 := by
    obtain ⟨x,hw,nx,z,hz,init⟩ := failure i
    have ls : 1/Q^4 ≤ 1/384 := one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num : (384:ℝ) ≤ 100^4) (pow_le_pow_left₀ (by norm_num) bounds.qp 4))
    obtain ⟨d,eq⟩ := Nat.exists_eq_succ_of_ne_zero bounds.depth.ne'
    rw [Nat.succ_eq_add_one] at eq
    have bound : mergeRadius H B (d+1) ≤ Q^2 := by rw [← eq]; exact fit
    obtain ⟨y,word,ny,sm⟩ := h.improve bp bound ls i hw nx hz init
    rw [← eq] at word sm
    exact ⟨y,word,ny,sm.trans bounds.shrink⟩
  have joined : ∃ x ∈ ball A (startRadius X), x ≠ 1 ∧ ∀ i ∈ T, U.motion (E i) x ≤ 1/Q^2 := by
    rcases T.eq_empty_or_nonempty with empty|ne
    · obtain ⟨x,hx,nx⟩ := letter
      exact ⟨x,subset_ball (start_letter reg) hx,nx,by simp [empty]⟩
    obtain ⟨x,hw,nx,sm⟩ := h.balanced rp (by positivity : 0 ≤ 1/Q^3)
      (j:=witnessDepth X) (start_fits reg) T ne (num.le.trans bounds.card) (fun i _ => start i)
    exact ⟨x,hw,nx,fun i hi => (sm i hi).trans bounds.merge⟩
  obtain ⟨x,hw,nx,sm⟩ := joined
  exact ⟨x,hw,nx,fun i =>
    (test x (ball_mono (start_fits reg) hw) sm i).trans (by gcongr; norm_num)⟩

variable [Fintype G] [DecidableEq G]

theorem projections (reg : Regime k X)
    (move : ∀ x ∈ ball A (radiusScale k X^2), ∀ y ∈ ball A (radiusScale k X^2),
      x ≠ 1 → y ≠ 1 → ∃ g ∈ ball A (⌈2*X⌉₊:ℝ), ⁅x,g*y*g⁻¹⁆ ≠ 1)
    {S : Finset G} (inc : A ⊆ S) (r : ℕ) :
    LocalMerge A (regularAction G)
      (fun i : Subtype ((regularAction G).AdmissibleProjection S (radiusScale k X) r) => i.val)
      ⌈2*X⌉₊ (radiusScale k X^2) (1/radiusScale k X^4) := by
  have qp : 0 < radiusScale k X := exp_pos _
  have xp := reg.positive
  have fit : (⌈2*X⌉₊:ℝ) ≤ radiusScale k X^2 := by
    have le := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*X)
    have q := reg.dominates_fixed (show 1 ≤ 10^20 by norm_num)
    rw [pow_one] at q
    nlinarith only [reg.large,le,q]
  refine ⟨Nat.cast_nonneg _,fit,by positivity,move,
    fun i => i.property.projection.isIdempotentElem,?_,?_⟩
  · intro i
    rw [← opNorm_eq_norm]
    exact i.property.projection.opNorm_le_one
  · intro i x hw
    apply ((regularAction G).leak_word _ (sq_nonneg _)
      (by positivity : 0 ≤ 1/radiusScale k X^6)
      (fun y hy => i.property.almost y (inc hy)) hw).trans
    exact le_of_eq (by field_simp)

theorem witness_start [Nontrivial G] (reg : Regime k X) (adm : Admissible A)
    (move : ∀ x ∈ ball A (radiusScale k X^2), ∀ y ∈ ball A (radiusScale k X^2),
      x ≠ 1 → y ≠ 1 → ∃ g ∈ ball A (⌈2*X⌉₊:ℝ), ⁅x,g*y*g⁻¹⁆ ≠ 1)
    (S : Finset G) (inc : A ⊆ S) (cover : S ⊆ ball A (⌈4*X⌉₊:ℝ))
    (vol : log ((ball A (radiusScale k X^3)).card:ℝ) ≤ X) (r : ℕ)
    (failure : ∀ E, (regularAction G).AdmissibleProjection S (radiusScale k X) r E →
      ¬ (regularAction G).Separates S (1/10000) E) :
    ∃ x ∈ ball A (startRadius X), x ≠ 1 ∧
      ∀ E, (regularAction G).AdmissibleProjection S (radiusScale k X) r E →
        (regularAction G).motion E x ≤ 2/radiusScale k X := by
  have many : 1 < A.card := by
    have cp : (0:ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,adm.unit⟩)
    have hi := (lt_log_iff_exp_lt cp).mp adm.positive
    rw [exp_zero] at hi
    exact_mod_cast hi
  have bad (i : Subtype ((regularAction G).AdmissibleProjection S (radiusScale k X) r)) :
      ∃ x ∈ ball A (⌈4*X⌉₊:ℝ), x ≠ 1 ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ‖i.val * (regularAction G).shift x z * i.val‖ ≤ 1/10000 := by
    have b := failure _ i.property
    unfold UnitaryAction.Separates at b
    push Not at b
    obtain ⟨x,hx,nx,t⟩ := b
    exact ⟨x,cover hx,nx,t⟩
  obtain ⟨x,hx,nx,small⟩ := (projections reg move inc r).common reg vol
    (Finset.exists_mem_ne many 1) bad
  exact ⟨x,hx,nx,fun E hE => small ⟨E,hE⟩⟩

theorem witness_segment [Nontrivial G] (reg : Regime k X) (_adm : Admissible A)
    (move : ∀ x ∈ ball A (radiusScale k X^2), ∀ y ∈ ball A (radiusScale k X^2),
      x ≠ 1 → y ≠ 1 → ∃ g ∈ ball A (⌈2*X⌉₊:ℝ), ⁅x,g*y*g⁻¹⁆ ≠ 1)
    (Ω : Finset G) (inc : A ⊆ Ω) (r : ℕ) {x : G} (short : x ∈ ball A (startRadius X)) (ne : x ≠ 1)
    (init : ∀ E, (regularAction G).AdmissibleProjection Ω (radiusScale k X) r E →
      (regularAction G).motion E x ≤ 2/radiusScale k X) :
    ∃ f g : ℕ → G, f 0 = x ∧
      (∀ m < commutatorDepth k X, g m ∈ ball A (⌈2*X⌉₊:ℝ) ∧
        f (m+1) = ⁅f m,g m*f m*(g m)⁻¹⁆) ∧
      ∀ m ≤ commutatorDepth k X, f m ∈ ball A (radiusScale k X^2) ∧ f m ≠ 1 ∧
        ∀ E, (regularAction G).AdmissibleProjection Ω (radiusScale k X) r E →
          (regularAction G).motion E (f m) ≤ 2/radiusScale k X := by
  let Q := radiusScale k X
  have qp : 0 < Q := exp_pos _
  have q : 100 ≤ Q := reg.witness_bounds.qp
  have stable : 2 * (2/Q)^2 + 24 * (1/Q^4) ≤ 2/Q := by
    field_simp
    nlinarith only [q,sq_nonneg (Q-100),mul_le_mul_of_nonneg_right q (sq_nonneg Q)]
  have fit : mergeRadius ⌈2*X⌉₊ (startRadius X) (commutatorDepth k X) ≤ Q^2 :=
    reg.witness_bounds.fit
  obtain ⟨f,g,z,step,est⟩ := (projections reg move inc r).chain
    (zero_le_one.trans (start_letter reg)) fit stable short ne (fun i => init _ i.property)
  refine ⟨f,g,z,step,?_⟩
  intro m hm
  obtain ⟨word,nx,mv⟩ := est m hm
  exact ⟨word,nx,fun E hE => mv ⟨E,hE⟩⟩

end BabaiDiameter.LogLog.Window
