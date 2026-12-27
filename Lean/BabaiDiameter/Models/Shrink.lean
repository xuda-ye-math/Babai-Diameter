import BabaiDiameter.Models.Merge
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Quadratic improvement for a single projection, followed by an arbitrary
number of commutators with short conjugates. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Vtlean.NonVN Real
open scoped Matrix.Norms.L2Operator commutatorElement

noncomputable def shrinkBound (L : ℝ) (j : ℕ) : ℝ :=
  exp (-((2:ℝ)^j)) / 4 + 48 * L

theorem shrink_step {L : ℝ} (lp : 0 ≤ L) (ls : L ≤ 1/384) (j : ℕ) :
    2 * shrinkBound L j ^ 2 + 24 * L ≤ shrinkBound L (j+1) := by
  unfold shrinkBound
  rw [pow_succ (2:ℝ) j, mul_two, neg_add, exp_add]
  nlinarith only [sq_nonneg (exp (-((2:ℝ)^j)) / 4 - 48 * L),
    mul_le_mul_of_nonneg_right ls lp]

theorem shrink_start {L : ℝ} (lp : 0 ≤ L) : 1 / 10000 + L ≤ shrinkBound L 0 := by
  unfold shrinkBound
  rw [pow_zero, exp_neg]
  have low := one_div_le_one_div_of_le (exp_pos 1) exp_one_lt_three.le
  simp only [one_div] at low
  linarith only [low,lp]

theorem mergeRadius_pos {H R : ℝ} (hp : 0 ≤ H) (rp : 0 ≤ R) (j : ℕ) :
    0 ≤ mergeRadius H R j :=
  le_trans (by simpa [mergeRadius] using rp : 0 ≤ mergeRadius H R 0)
    (mergeRadius_mono hp rp (Nat.zero_le j))

namespace MergeData
variable {G : Type*} [Group G] {I : Type*} [Fintype I] [DecidableEq I]
  {A : Finset G} {U : UnitaryAction G I} {ι : Type*} {E : ι → Matrix I I ℂ}
  {H K L R b : ℝ} {j : ℕ} (h : MergeData A U E H K L)
include h

theorem improve (rp : 0 ≤ R) (fit : mergeRadius H R (j+1) ≤ K)
    (ls : L ≤ 1/384) (i : ι) {x : G} (word : x ∈ ball A R) (nx : x ≠ 1)
    {z : ℂ} (hz : ‖z‖ = 1) (initial : ‖E i * U.shift x z * E i‖ ≤ 1 / 10000) :
    ∃ y ∈ ball A (mergeRadius H R (j+1)), y ≠ 1 ∧ U.motion (E i) y ≤ shrinkBound L (j+1) := by
  have step (m : ℕ) (fm : mergeRadius H R (m+1) ≤ K)
      {w : G} (hw : w ∈ ball A (mergeRadius H R m)) (nw : w ≠ 1)
      {c : ℂ} (hc : ‖c‖ = 1) (small : U.defect (E i) w c ≤ shrinkBound L m) :
      ∃ y ∈ ball A (mergeRadius H R (m+1)), y ≠ 1 ∧ U.motion (E i) y ≤ shrinkBound L (m+1) := by
    have hp := h.hp
    have cap := (mergeRadius_mono hp rp (Nat.le_succ m)).trans fm
    obtain ⟨g,_,nonzero,len,err⟩ := h.merge (mergeRadius_pos hp rp m) cap hw hw nw nw
    refine ⟨_,ball_mono ((mergeRadius_step H R m).trans (by linarith)) len,nonzero,?_⟩
    apply (err i c c hc hc).trans
    apply le_trans _ (shrink_step h.lp ls m)
    have sq := pow_le_pow_left₀ (by exact norm_nonneg _ : 0 ≤ U.defect (E i) w c) small 2
    linarith only [sq]
  induction j with
  | zero =>
    have zero : mergeRadius H R 0 = R := by simp [mergeRadius]
    have bound := (mergeRadius_mono h.hp rp (Nat.le_succ 0)).trans fit
    rw [zero] at bound
    exact step 0 fit (by rwa [zero] : x ∈ ball A (mergeRadius H R 0)) nx hz
      ((U.defect_compression _ x z (h.idem i) (h.contractive i)).trans
        ((add_le_add initial (h.almost i _ (ball_mono bound word))).trans (shrink_start h.lp)))
  | succ j ih =>
    obtain ⟨y,hw,nw,small⟩ := ih ((mergeRadius_mono h.hp rp (Nat.le_succ _)).trans fit)
    exact step (j+1) fit hw nw norm_one small

theorem chain (rp : 0 ≤ R) (fit : mergeRadius H R j ≤ K)
    (stable : 2 * b^2 + 24*L ≤ b)
    {x : G} (word : x ∈ ball A R) (nx : x ≠ 1) (small : ∀ i, U.motion (E i) x ≤ b) :
    ∃ f g : ℕ → G, f 0 = x ∧
      (∀ m < j, g m ∈ ball A H ∧ f (m+1) = ⁅f m,g m * f m * (g m)⁻¹⁆) ∧
      ∀ m ≤ j, f m ∈ ball A K ∧ f m ≠ 1 ∧ ∀ i, U.motion (E i) (f m) ≤ b := by
  classical
  let B := {w : G // w ≠ 1}
  have choose (w : B) := h.conjugate w w w.property w.property
  choose conjugator short nz using choose
  let step : B → B := fun w => ⟨_, nz w⟩
  let s := fun m : ℕ => step^[m] (⟨x, nx⟩ : B)
  let f := fun m => (s m).val
  let g := fun m => conjugator (s m)
  have term (m : ℕ) : f (m+1) = ⁅f m,g m * f m * (g m)⁻¹⁆ := by
    simp only [f,s,Function.iterate_succ_apply',g,step]
  refine ⟨f,g,rfl,fun m _ => ⟨short _,term _⟩,?_⟩
  intro m le
  have aux : f m ∈ ball A (mergeRadius H R m) ∧ ∀ i, U.motion (E i) (f m) ≤ b := by
    induction m with
    | zero =>
      rw [show f 0 = x from rfl]
      exact ⟨by simpa [mergeRadius] using word,small⟩
    | succ m ih =>
      have bound := (Nat.le_succ m).trans le
      obtain ⟨hw,sm⟩ := ih bound
      have hp := h.hp
      have cap := (mergeRadius_mono hp rp bound).trans fit
      have hm : g m ∈ ball A H := short _
      rw [term]
      refine ⟨ball_mono ((mergeRadius_step H R m).trans (by linarith))
        (commutator_word hp (mergeRadius_pos hp rp m) hw hw hm), ?_⟩
      intro i
      have leak := h.almost i _ (ball_mono cap hw)
      apply (U.motion_merge _ _ _ _ 1 1 (h.idem i) (h.contractive i) norm_one norm_one leak leak
        (h.almost i _ (ball_mono h.fits hm))).trans
      have sq := pow_le_pow_left₀ (by exact norm_nonneg _ : 0 ≤ U.motion (E i) (f m)) (sm i) 2
      unfold UnitaryAction.motion at sq
      linarith only [sq,stable]
  exact ⟨ball_mono ((mergeRadius_mono h.hp rp le).trans fit) aux.1, (s m).property, aux.2⟩

end MergeData
end BabaiDiameter
