import BabaiDiameter.LogLog.QuantumLabelGain

/-! An integer radius at which an extra layer of thickness at least
P¹⁰⁰ costs only a relative P⁻⁷ increase in cardinality. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

private theorem slow_step {P q : ℝ} (f : ℕ → ℝ) (start : 0 ≤ f 0)
    (cap : ∀ n, f n ≤ P) {N : ℕ} (budget : P < (N:ℝ)*q) :
    ∃ i < N, f (i+1) ≤ f i + q := by
  by_contra! bad
  have lower (i : ℕ) (hi : i ≤ N) : (i:ℝ)*q ≤ f i := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left (ih (Nat.le_of_succ_le hi)) q).trans (bad i hi).le
  exact budget.not_ge ((lower N le_rfl).trans (cap N))

private theorem log_step {P : ℝ} (hp : 1 ≤ P) :
    1 / (2*P^7) ≤ log (1 + 1/P^7) := by
  have p : 0 < P := zero_lt_one.trans_le hp
  have z : 1 ≤ P^7 := one_le_pow₀ hp
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
  field_simp
  linarith

private theorem steps_budget {P : ℝ} (hp : 10^30 ≤ P) :
    P < (⌈P^9⌉₊:ℝ) * (1/(2*P^7)) := by
  have p : 0 < P := by linarith
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (Nat.le_ceil (P^9)) (by positivity))
  field_simp
  linarith

private theorem radius_interval {P : ℝ} (hp : 10^30 ≤ P) {i : ℕ} (hi : i < ⌈P^9⌉₊) :
    P^100 ≤ (((i+1)*⌈P^100⌉₊ : ℕ):ℝ) ∧ (((i+1)*⌈P^100⌉₊ : ℕ):ℝ) ≤ P^110 := by
  have p : 1 ≤ P := by linarith
  rw [Nat.cast_mul]
  refine ⟨(Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast Nat.succ_pos i)),?_⟩
  have top (n : ℕ) : (⌈P^n⌉₊:ℝ) ≤ 2 * P^n :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith [one_le_pow₀ (n:=n) p])
  have a : ((i+1:ℕ):ℝ) ≤ 2 * P^9 := (Nat.cast_le.mpr hi).trans (top 9)
  apply (mul_le_mul a (top 100) (by positivity) (by positivity)).trans
  calc
    _ = 4 * P^109 := by ring
    _ ≤ P * P^109 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [← pow_succ']

theorem slow_radius {P : ℝ} (large : 10^30 ≤ P) (f : ℝ → ℝ)
    (lower : ∀ r, 0 ≤ r → 1 ≤ f r)
    (upper : ∀ r, 0 ≤ r → log (f r) ≤ P)
    (mono : Monotone f) :
    ∃ t : ℕ, P^100 ≤ (t:ℝ) ∧ (t:ℝ) ≤ P^110 ∧
      f (t + P^100) ≤ (1 + 1/P^7) * f t := by
  let w := ⌈P^100⌉₊
  let r (i : ℕ) : ℝ := ((i+1)*w:ℕ)
  have p : 1 ≤ P := by linarith
  have z (i : ℕ) : 0 ≤ r i := Nat.cast_nonneg _
  have pos (i : ℕ) : 0 < f (r i) := zero_lt_one.trans_le (lower _ (z i))
  obtain ⟨i,hi,b⟩ := slow_step (fun i => log (f (r i))) (Real.log_nonneg (lower _ (z 0)))
    (fun i => upper _ (z i)) (steps_budget large)
  obtain ⟨lo,up⟩ := radius_interval large hi
  refine ⟨(i+1)*w,lo,up,?_⟩
  have e : r (i+1) = r i + w := by unfold r; rw [Nat.succ_mul,Nat.cast_add]
  have rr : r i + P^100 ≤ r (i+1) := by rw [e]; exact add_le_add_right (Nat.le_ceil _) _
  apply (mono rr).trans
  apply (Real.log_le_log_iff (pos _) (mul_pos (by positivity) (pos i))).mp
  rw [Real.log_mul (by positivity) (pos i).ne',add_comm (log _)]
  exact b.trans (add_le_add_right (log_step p) _)

end BabaiDiameter.LogLog.Quantum
