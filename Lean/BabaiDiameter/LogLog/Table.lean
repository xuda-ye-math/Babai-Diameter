import BabaiDiameter.LogLog.Gauge
import BabaiDiameter.Foundations.Balls

/-! Elementary moves for generating tables. All word and displacement balls
use the same undirected convention, including the empty word. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Vtlean.NonVN Vtlean.FiniteSimple Real
variable {Q : Type*} [Group Q] {A : Finset Q}

theorem ball_strict (gen : Subgroup.closure (A : Set Q) = ⊤) {r : ℝ} (hr : 0 ≤ r)
    (miss : ¬ ∀ x, x ∈ ball A r) : ball A r ⊂ ball A (r+1) := by
  refine ⟨ball_mono (by linarith),?_⟩
  intro back
  apply miss
  intro x
  have hx : x ∈ Subgroup.closure (A : Set Q) := by rw [gen]; trivial
  induction hx using Subgroup.closure_induction_right with
  | one => exact one_ball _ _
  | mul_right x _ y hy ih =>
    exact back (mem_ball_mul hr zero_le_one ih (subset_ball le_rfl hy))
  | mul_inv_cancel x _ y hy ih =>
    exact back (mem_ball_mul hr zero_le_one ih (mem_ball_inv (subset_ball le_rfl hy)))

theorem growing_ball (gen : Subgroup.closure (A : Set Q) = ⊤)
    {k : ℕ} (miss : ¬ ∀ x, x ∈ ball A (k : ℝ)) :
    k < (ball A (k : ℝ)).card := by
  induction k with
  | zero => exact Finset.card_pos.mpr ⟨1,one_ball _ _⟩
  | succ k ih =>
    rw [Nat.cast_succ] at miss ⊢
    have h : ¬ ∀ x, x ∈ ball A (k : ℝ) := fun full =>
      miss fun x => ball_mono (by linarith) (full x)
    exact lt_of_le_of_lt (ih h) (Finset.card_lt_card (ball_strict gen (by positivity) h))

theorem table_enlarge (D : BallSystem Q) (a : Admissible A)
    {k : ℕ} (pos : 1 ≤ (k : ℝ)) (sub : A ⊆ D.sets 1)
    (miss : ¬ ∀ x, x ∈ D.sets k) :
    Admissible (ball A k) ∧ ball A k ⊆ D.sets k ∧ log (k : ℝ) ≤ log (ball A k).card := by
  have inc : ball A k ⊆ D.sets k := by
    simpa only [mul_one] using D.words zero_le_one (Nat.cast_nonneg k) sub
  refine ⟨(wordBalls A).admissible (zero_le_one.trans pos) (subset_ball pos) a.generates,inc,?_⟩
  exact log_le_log (zero_lt_one.trans_le pos)
    (Nat.cast_le.mpr (growing_ball (k:=k) a.generates (fun h => miss fun x => inc (h x))).le)

theorem table_lower [Nontrivial Q] (a : Admissible A) : log 2 ≤ log (A.card : ℝ) := by
  have big := (log_pos_iff (Nat.cast_nonneg _)).mp a.positive
  have : 2 ≤ A.card := Nat.one_lt_cast.mp big
  exact log_le_log (by norm_num) (by exact_mod_cast this)

theorem table_upper [Finite Q] (a : Admissible A) {N : ℕ} (size : Nat.card Q ≤ N) :
    log (A.card : ℝ) ≤ log (N : ℝ) := by
  let _ := Fintype.ofFinite Q
  apply log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,a.unit⟩))
  rw [Nat.cast_le]
  exact (Finset.card_le_univ A).trans ((Nat.card_eq_fintype_card.symm.le).trans size)

theorem table_floor [Nontrivial Q] [Finite Q] (D : BallSystem Q) (a : Admissible A)
    {r : ℝ} (pos : 0 < r) (sub : A ⊆ D.sets r) (miss : ¬ ∀ x, x ∈ D.sets 1)
    {N : ℕ} (h : Nat.card Q ≤ N) : - log (N : ℝ) ≤ log r := by
  have p : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.card_pos.trans_le h)
  have b : 1 < (N : ℝ) * r := by
    by_contra! low
    apply miss
    have full := (diam_le_iff a.generates (Nat.cast_nonneg N)).mp
      (Nat.cast_le.mpr ((diam_lt_order a.generates).le.trans h))
    exact fun x => D.mono low (D.words pos.le p.le sub (full x))
  linarith only [log_pos b,log_mul p.ne' pos.ne']

theorem table_recovery [Nontrivial Q] [Finite Q] (D T : BallSystem Q)
    (x : Reading) (a : Admissible A) (sub : A ⊆ D.sets x.r)
    {N : ℕ} (h : Nat.card Q ≤ N) {U P L : ℝ} (ready : x.Ready U P)
    (recover : ∀ z, z ∈ D.sets 1 → 1 + 2 * x.δ ≤ P^2 → z ∈ T.sets L)
    (exclude : ¬ ∀ z, z ∈ T.sets L) : - log (N : ℝ) ≤ log x.r :=
  table_floor D a x.rp sub (fun all => exclude fun z => recover z (all z) (Reading.Ready.unit x ready)) h

end BabaiDiameter.LogLog
