import BabaiDiameter.LogLog.TraceAverage

/-! One relative boundary estimate suffices for every conjugation
average in the iteration. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Trace
open Matrix Real Finset Balance Motion
open scoped ComplexOrder
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]

theorem increment {e : ℝ} (p : 0 < e) (h : e ≤ 1) :
    e/2 ≤ log (1+e) := by
  apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_eq_one_div,le_sub_comm,div_le_iff₀ (by positivity : 0 < 1+e)]
  nlinarith only [p,h]

theorem find_step (f : ℕ → ℝ) {N : ℕ} {e : ℝ} (base : 0 ≤ f 0)
    (lim : f N < N*e) : ∃ i < N, f (i+1) ≤ e + f i := by
  by_contra! bad
  have step (i : ℕ) (le : i ≤ N) : i*e ≤ f i := by
    induction i with
    | zero => simpa using base
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (add_le_add_right (ih (by omega)) _).trans (bad i le).le
  exact lim.not_ge (step N le_rfl)

theorem steps {X : ℝ} (large : 10^40 ≤ X) (N : ℕ) :
    X < X^(2+N)*log (1+1/X^N) := by
  have x : 1 < X := by linarith
  have xp := zero_lt_one.trans x
  have inc := increment (e:=1/X^N) (by positivity)
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ x.le) |>.trans (by norm_num))
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left inc (by positivity : 0 ≤ X^(2+N)))
  rw [pow_add]
  field_simp
  nlinarith only [large]

set_option maxRecDepth 15000 in
theorem boundary (V : BallSystem G) {s : ℝ} {X : ℕ}
    (large : 10^40 ≤ X) (sp : 0 ≤ s)
    (vol : log ((V.sets (s*(X:ℝ)^1500)).card:ℝ) ≤ X) :
    ∃ v : ℝ, 0 ≤ v ∧ s+v ≤ s*(X:ℝ)^1500 ∧
      ((V.sets (s+v)).card:ℝ) ≤ (1+1/(X:ℝ)^1000)*(V.sets v).card := by
  have big : (10:ℝ)^40 ≤ X := by exact_mod_cast large
  have x : 1 < (X:ℝ) := by linarith only [big]
  have xp := zero_lt_one.trans x
  let f (i : ℕ) := log ((V.sets (s*i)).card:ℝ)
  have c (i : ℕ) : 0 < ((V.sets (s*i)).card:ℝ) :=
    Nat.cast_pos.mpr (V.positive (by positivity))
  have room : (↑(X^1002 : ℕ):ℝ) ≤ (X:ℝ)^1500 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ x.le (by decide)
  have b : f (X^1002) ≤ X :=
    (log_le_log (c _) (Nat.cast_le.mpr (card_le_card
      (V.mono (mul_le_mul_of_nonneg_left room sp))))).trans vol
  have growth : (X:ℝ) < (↑(X^1002 : ℕ):ℝ)*log (1+1/(X:ℝ)^1000) := by
    rw [Nat.cast_pow]
    exact steps big 1000
  obtain ⟨i,hi,le⟩ := find_step f
    (log_nonneg (Nat.one_le_cast.mpr (V.positive (by positivity)))) (b.trans_lt growth)
  refine ⟨s*i,by positivity,?_,?_⟩
  · rw [← mul_one_add,add_comm,← Nat.cast_succ]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hi).trans room) sp
  · rw [← mul_one_add,add_comm (1:ℝ),← Nat.cast_succ]
    apply (log_le_log_iff (c _) (mul_pos (by positivity) (c i))).mp
    rw [log_mul (by positivity) (c i).ne']
    exact le

end BabaiDiameter.LogLog.Trace
