import BabaiDiameter.LogLog.PackingArrayBasis

/-! Margins for the spectral decomposition and the final separation test. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Spectral
open Matrix Real Finset HS Quantum Diagonal
open scoped Classical commutatorElement ComplexOrder MatrixOrder

def err (k : ℝ) := 100/k^1000
def loss (k : ℝ) := 1/k^20

variable {k δ : ℝ}

theorem loss_pos (big : 10^30 ≤ k) : 0 < loss k := PhaseRows.gap_pos big

theorem err_pos (big : 10^30 ≤ k) : 0 < err k := by
  have := PhaseRows.pos big
  unfold err
  positivity

theorem delta_pos (big : 10^30 ≤ k) (gap : 1/k^2 ≤ δ) : 0 < δ := by
  have := PhaseRows.pos big
  exact lt_of_lt_of_le (by positivity) gap

theorem phase_small (big : 10^30 ≤ k) (gap : 1/k^2 ≤ δ) :
    1/k^10 ≤ δ/100 := by
  have kp := PhaseRows.pos big
  refine le_trans ?_ (div_le_div_of_nonneg_right gap (by norm_num : (0:ℝ) ≤ 100))
  have e : 100 ≤ k^8 := (le_trans (by norm_num) (PhaseRows.huge big)).trans
    (le_self_pow₀ (PhaseRows.base big) (by decide))
  field_simp
  exact e

private theorem strong (big : 10^30 ≤ k) (gap : 1/k^2 ≤ δ) :
    1000000*loss k ≤ δ^2 := by
  have kp := PhaseRows.pos big
  have e : 1000000 ≤ k^16 := (le_trans (by norm_num) big).trans
    (le_self_pow₀ (PhaseRows.base big) (by decide))
  unfold loss
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) gap 2)
  field_simp
  exact e

set_option maxRecDepth 4096 in
theorem err_le (big : 10^30 ≤ k) : err k ≤ loss k := by
  have kp := PhaseRows.pos big
  have e : 100 ≤ k^980 := (le_trans (by norm_num) big).trans
    (le_self_pow₀ (PhaseRows.base big) (by decide))
  unfold err loss
  field_simp
  exact e

set_option maxRecDepth 8192 in
theorem pay (big : 10^30 ≤ k) : (2 + k + k + k*k)*err k ≤ (1/k^100)^2 * loss k := by
  have kp := PhaseRows.pos big
  have e : 500 ≤ k^778 := (le_trans (by norm_num) big).trans
    (le_self_pow₀ (PhaseRows.base big) (by decide))
  have coarse : 2+k+k+k*k ≤ 5*k^2 := by nlinarith only [PhaseRows.huge big]
  exact (mul_le_mul_of_nonneg_right coarse (err_pos big).le).trans (by
    unfold err loss
    field_simp
    linarith only [e])

theorem separated (big : 10^30 ≤ k) (gap : 1/k^2 ≤ δ) {v : ℝ}
    (bound : (δ/3)^2 ≤ 4*(err k+err k+4*err k+v)) : δ^2/100 ≤ v := by
  linarith only [bound,err_le big,strong big gap,loss_pos big]

theorem decode (big : 10^30 ≤ k) (gap : 1/k^2 ≤ δ) :
    (δ/100)^2 + 4*(loss k + loss k) < δ^2/100 := by
  linarith only [strong big gap,loss_pos big]

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I] {V : BallSystem G}
    {U : G →* Matrix I I ℂ} {ρ : Matrix I I ℂ} {d T : ℝ} {Z : Finset G}

namespace Data

theorem large (h : Data V U ρ k d T δ) : 4 ≤ T := by
  exact le_trans (by norm_num) (h.big.trans
    ((le_self_pow₀ (PhaseRows.base h.big) (by decide : (1000000:ℕ) ≠ 0)).trans h.room))

theorem cost (h : Data V U ρ k d T δ) : 1/T ≤ 1/(k^1000)^300 := by
  have kp := PhaseRows.pos h.big
  rw [← pow_mul]
  exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ (PhaseRows.base h.big)
    (by decide : (1000:ℕ)*300 ≤ 1000000)).trans h.room)

theorem scales (h : Data V U ρ k d T δ) : 10^10 ≤ k^1000 ∧ log (4*d) ≤ k^1000 := by
  have u := PhaseRows.base h.big
  exact ⟨(le_trans (by norm_num) h.big).trans (le_self_pow₀ u (by decide)),
    h.size.trans ((div_le_self (sq_nonneg _) (by norm_num)).trans
      (pow_le_pow_right₀ u (by decide)))⟩

set_option maxRecDepth 8192 in
theorem limit (h : Data V U ρ k d T δ) {n : ℕ} (np : 1 ≤ n) :
    2*(1/(k^1000)^n) ≤ err k := by
  have p := one_le_pow₀ (n:=1000) (PhaseRows.base h.big)
  have kp := zero_lt_one.trans_le p
  rw [← mul_div_assoc,mul_one]
  exact div_le_div₀ (by norm_num) (by norm_num) kp (le_self_pow₀ p (by omega))

theorem single_loss (h : Data V U ρ k d T δ) :
    (1/T)^2 ≤ err k := by
  have tp := h.large
  have pos : 0 < T := by linarith only [tp]
  have m := (sq_le (by positivity : 0 ≤ 1/T) (by rw [div_le_iff₀ pos]; linarith only [tp])).trans h.cost
  exact m.trans ((le_mul_of_one_le_left (by have := PhaseRows.pos h.big; positivity)
    (by norm_num : (1:ℝ) ≤ 2)).trans (h.limit (by decide)))

end Data

end BabaiDiameter.LogLog.Packing.Spectral
