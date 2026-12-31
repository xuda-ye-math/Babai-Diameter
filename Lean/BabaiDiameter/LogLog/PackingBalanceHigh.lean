import BabaiDiameter.LogLog.PackingBalanceCover
import BabaiDiameter.LogLog.PackingBalanceKernel

/-! Classification by the score gives the required covering and local bounds. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Balance
open Real Finset
open scoped Classical

variable {I : Type} [Fintype I] {p : Law I} {ρ : I → I → ℝ} {b : I → ℝ} {k d t : ℝ}

private theorem tail {x : ℝ} (kp : 0 < k) (far : 1/k^39 < x) :
    exp (-x^2*k^80) ≤ exp (-k^2) := by
  have e : k ≤ x * k^40 := by
    rw [pow_succ k 39,← mul_assoc]
    exact le_mul_of_one_le_left kp.le ((div_lt_iff₀ (pow_pos kp 39)).mp far).le
  have e' := pow_le_pow_left₀ kp.le e 2
  rw [mul_pow,← pow_mul] at e'
  rw [exp_le_exp,neg_mul,neg_le_neg_iff]
  exact e'

private theorem negligible (p : Law I) (big : 10^30 ≤ k) (size : (Fintype.card I:ℝ) ≤ d)
    (upper : log d ≤ k^2/10) :
    2 * (exp (-k^2) * Fintype.card I)^2 ≤ (k^4/d)/2 := by
  have _ : Nonempty I := ⟨p.support_nonempty.choose⟩
  have d1 : 1 ≤ d := le_trans (by exact_mod_cast Fintype.card_pos (α := I)) size
  have dp := zero_lt_one.trans_le d1
  have e : exp (-k^2) * d * d ≤ 1 := by
    rw [← exp_log dp,← exp_add,← exp_add,exp_le_one_iff]
    linarith only [upper,sq_nonneg k]
  have m : exp (-k^2) * Fintype.card I ≤ 1/d :=
    (mul_le_mul_of_nonneg_left size (exp_pos _).le).trans ((le_div_iff₀ dp).mpr e)
  have m' : exp (-k^2) * Fintype.card I ≤ 1 := m.trans (one_div_le_one_div_of_le
    zero_lt_one d1 |>.trans one_div_one.le)
  have k4 : 4 ≤ k^4 := by
    have kn : 1 ≤ k := by linarith only [big]
    exact (show 4 ≤ k from by linarith only [big]).trans (le_self_pow₀ kn (by decide))
  have e' := (mul_le_of_le_one_right (by positivity) m').trans m
  rw [← sq] at e'
  have le := div_le_div_of_nonneg_right k4 dp.le
  rw [← mul_one_div (4:ℝ)] at le
  linarith only [e',le]

theorem high (big : 10^30 ≤ k) (size : (Fintype.card I:ℝ) ≤ d)
    (upper : log d ≤ k^2/10) (refl : ∀ i, ρ i i = 0)
    (pp : ∀ i, 0 < p.mass i) (a : Balanced p (kernel ρ k) b)
    (good : psd (kernel ρ k)) (i : I) (hi : k^4/d ≤ score (b i)) :
    (k^4/d)/4 ≤ p.pr (fun j => ρ i j ≤ 1/k^39) := by
  have kp : 0 < k := by linarith only [big]
  have e := local_large a pp (diag refl k) good i (fun j => ρ i j ≤ 1/k^39)
    (exp_pos (-k^2)).le (fun _ h => tail kp (not_le.mp h))
  linarith only [hi,e,negligible p big size upper]

omit [Fintype I] in
theorem low (big : 10^30 ≤ k) (nn : ∀ i j, 0 ≤ ρ i j) (refl : ∀ i, ρ i i = 0)
    (symm : ∀ i j, ρ i j = ρ j i) (tri : ∀ i j l, ρ i l ≤ ρ i j + ρ j l)
    (diam : ∀ i j, ρ i j ≤ 2) (a : Balanced p (kernel ρ k) b) (i : I)
    (lo : score (b i) ≤ 2*(k^4/d)) : p.pr (fun j => ρ i j ≤ 1/k^81) ≤ 8*k^4/d := by
  have e := local_small a (diag refl k) i (fun j => ρ i j ≤ 1/k^81)
    (fun _ h => near_rows big nn symm tri diam h)
  rw [mul_div_assoc]
  linarith only [e,lo]

theorem diameter_cost (big : 10^30 ≤ k) : 4 * (1/k^39) ≤ 1/k^30 := by
  have kp : 0 < k := by linarith only [big]
  have k9 : 4 ≤ k^9 := by
    have kn : 1 ≤ k := by linarith only [big]
    exact (show 4 ≤ k from by linarith only [big]).trans (le_self_pow₀ kn (by decide))
  rw [mul_one_div,div_le_div_iff₀ (pow_pos kp 39) (pow_pos kp 30),one_mul,
    show (39:ℕ) = 9+30 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_right k9 (pow_pos kp _).le

end BabaiDiameter.LogLog.Packing.Balance
