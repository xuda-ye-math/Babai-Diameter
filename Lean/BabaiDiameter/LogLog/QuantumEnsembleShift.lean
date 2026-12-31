import BabaiDiameter.LogLog.QuantumBitProducts

/-! A longer averaging scale for conjugation invariance of the ensemble. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {G : Type} [Group G] [Fintype G] {P : ℝ}

private theorem radius_for_shift {q r : ℝ} (hp : 1 ≤ P) (hq : 1 ≤ q) (hr : 0 ≤ r)
    (f : ℝ → ℝ) (low : ∀ t, 0 ≤ t → 1 ≤ f t) (high : ∀ t, 0 ≤ t → log (f t) ≤ P) :
    ∃ t, r ≤ t ∧ t ≤ 5*P*q*r ∧ f (t+r) ≤ (1+1/q)*f t := by
  let R (i : ℕ) := ((i:ℝ)+1)*r
  have z (i : ℕ) : 0 ≤ R i := by unfold R; positivity
  have pos (i : ℕ) := zero_lt_one.trans_le (low _ (z i))
  have step (i : ℕ) : R (i+1) = R i + r := by unfold R; rw [Nat.cast_add,Nat.cast_one]; ring
  have p : 0 < P := zero_lt_one.trans_le hp
  have u : 0 < q := zero_lt_one.trans_le hq
  let N := ⌈4*P*q⌉₊
  have cap : (N:ℝ) ≤ 5*P*q := by
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*P*q)).le.trans
    linarith [one_le_mul_of_one_le_of_one_le hp hq]
  by_contra! bad
  have more (i : ℕ) (hi : i < N) :
      log (f (R i)) + 1/(2*q) ≤ log (f (R (i+1))) := by
    have left : r ≤ R i := le_mul_of_one_le_left hr (by simp)
    have right : R i ≤ 5*P*q*r := by
      apply mul_le_mul_of_nonneg_right _ hr
      rw [← Nat.cast_succ]
      exact (Nat.cast_le.mpr hi).trans cap
    have t := Real.log_le_log (mul_pos (by positivity) (pos i)) (bad (R i) left right).le
    rw [Real.log_mul (by positivity) (pos i).ne',add_comm,← step] at t
    apply le_trans _ t
    apply add_le_add_right
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
    field_simp
    linarith
  have lower (i : ℕ) (hi : i ≤ N) : (i:ℝ)*(1/(2*q)) ≤ log (f (R i)) := by
    induction i with
    | zero => simpa using Real.log_nonneg (low _ (z 0))
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left (ih (Nat.le_of_succ_le hi)) _).trans (more i hi)
  have impossible : 4*P*q * (1/(2*q)) ≤ P :=
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)).trans
      ((lower N le_rfl).trans (high _ (z N)))
  field_simp at impossible
  linarith

theorem ensemble_shift (V : BallSystem G) (H : Subgroup G) (large : 10^400 ≤ P)
    (size : log (Nat.card G) ≤ P) :
    ∃ t : ℝ, 3*P^100000 ≤ t ∧ t ≤ P^500000 ∧
      ∃ h : (subgroupBall V H t).Nonempty, ∀ x ∈ H, x ∈ V.sets (3*P^100000) →
        statDist ((unifOn _ h).map fun g => x*g) (unifOn _ h) ≤ 1/P^350000 := by
  have hundred : (10:ℝ)^2 ≤ P :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : (2:ℕ) ≤ 400)).trans large
  have hp : 1 ≤ P := by linarith only [hundred]
  let f (r : ℝ) := ((subgroupBall V H r).card:ℝ)
  have lower (r : ℝ) (hr : 0 ≤ r) : 1 ≤ f r := by
    unfold f
    exact_mod_cast show 1 ≤ (subgroupBall V H r).card from
      Finset.card_pos.mpr (subgroupBall_nonempty V H hr)
  have upper (r : ℝ) (hr : 0 ≤ r) : log (f r) ≤ P := by
    apply le_trans _ size
    apply Real.log_le_log (zero_lt_one.trans_le (lower r hr))
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  have hr : 0 ≤ 3*P^100000 := by positivity
  obtain ⟨t,lo,up,b⟩ := radius_for_shift hp (one_le_pow₀ (n:=350000) hp) hr f lower upper
  have limit : 5*P*P^350000*(3*P^100000) ≤ P^500000 := by
    calc
      _ = 15*P^450001 := by ring
      _ ≤ P*P^450001 := mul_le_mul_of_nonneg_right (by linarith only [hundred]) (pow_nonneg (zero_le_one.trans hp) _)
      _ ≤ P^500000 := (pow_succ' P 450001).symm.le.trans (pow_le_pow_right₀ hp (by decide))
  have tp := hr.trans lo
  refine ⟨t,lo,up.trans limit,subgroupBall_nonempty V H tp,?_⟩
  intro x hx xb
  apply translation_bound _ (subgroupBall_mono V H (le_add_of_nonneg_right hr)) _ b
  intro g hg
  obtain ⟨hj,hb⟩ := subgroupBall_mem.mp hg
  exact subgroupBall_mem.mpr ⟨H.mul_mem hx hj,V.mono (le_of_eq (add_comm _ _)) (V.mul hr tp xb hb)⟩

end BabaiDiameter.LogLog.Quantum
