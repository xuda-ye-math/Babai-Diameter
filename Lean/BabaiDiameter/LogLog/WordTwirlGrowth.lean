import BabaiDiameter.LogLog.QuantumSupplyOrdered

/-! A slowly growing ball at a radius adapted to the translation length. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum.WordTwirl
open Matrix Real Vtlean.NonVN
open scoped ComplexOrder MatrixOrder Classical

variable {P : ℝ}

theorem step_count (large : 10^30 ≤ P) :
    P < (⌈P^13⌉₊:ℝ) * log (1+1/P^11) := by
  have p : 0 < P := by linarith only [large]
  have one : 1 ≤ P^11 := one_le_pow₀ (by linarith only [large])
  have le : 1/(2*P^11) ≤ log (1+1/P^11) := by
    apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
    field_simp
    linarith
  apply lt_of_lt_of_le _ (mul_le_mul (Nat.le_ceil (P^13)) le (by positivity) (by positivity))
  field_simp
  linarith only [large]

theorem slow_growth (large : 10^30 ≤ P) (v : ℕ → ℝ) (lo : ∀ i, 1 ≤ v i)
    (hi : ∀ i, log (v i) ≤ P) :
    ∃ i : ℕ, (i:ℝ) ≤ P^14 ∧ v (i+1) ≤ (1+1/P^11)*v i := by
  have p : 0 < P := by linarith only [large]
  have pos (i : ℕ) := zero_lt_one.trans_le (lo i)
  by_contra! no
  have grow (i : ℕ) (h : i ≤ ⌈P^13⌉₊) : (i:ℝ)*log (1+1/P^11) ≤ log (v i) := by
    induction i with
    | zero => simpa using log_nonneg (lo 0)
    | succ i ih =>
      have len : (i:ℝ) ≤ P^14 := by
        apply (Nat.lt_ceil.mp h).le.trans
        exact pow_le_pow_right₀ (by linarith only [large]) (by decide)
      have step := log_le_log (mul_pos (by positivity) (pos i)) (no i len).le
      rw [log_mul (by positivity) (pos i).ne',add_comm] at step
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left (ih (Nat.le_of_succ_le h)) _).trans step
  exact (step_count large).not_ge ((grow _ le_rfl).trans (hi _))

variable {G : Type} [Group G] [Fintype G]

theorem slow_ball (F : Finset G) (large : 10^30 ≤ P) (size : log (Nat.card G) ≤ P)
    {r : ℝ} (pos : 0 ≤ r) :
    ∃ μ : _root_.Law G, μ.support ⊆ ball F (P^14*r) ∧
      ∀ x ∈ ball F r, statDist (μ.map (fun y => x*y)) μ ≤ 1/P^11 := by
  let v (i : ℕ) := ((ball F (i*r)).card:ℝ)
  have low (i : ℕ) : 1 ≤ v i := Nat.one_le_cast.mpr
    (Finset.card_pos.mpr ⟨1,one_ball _ _⟩)
  have upper (i : ℕ) : log (v i) ≤ P := by
    apply le_trans _ size
    apply log_le_log (zero_lt_one.trans_le (low _))
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  obtain ⟨i,small,step⟩ := slow_growth large v low upper
  have nonempty : (ball F (i*r)).Nonempty := ⟨1,one_ball _ _⟩
  refine ⟨unifOn _ nonempty,?_,?_⟩
  · rw [support_unifOn]
    exact ball_mono (mul_le_mul_of_nonneg_right small pos)
  intro x hx
  refine translation_bound (T:=ball F (((i+1:ℕ):ℝ)*r)) nonempty ?_ ?_ step
  · exact ball_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) pos)
  · intro y hy
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact mem_ball_mul pos (by positivity) hx hy

end BabaiDiameter.LogLog.Quantum.WordTwirl
