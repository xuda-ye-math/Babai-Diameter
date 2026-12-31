import BabaiDiameter.LogLog.QuantumPosition

/-! Uniform error bookkeeping for labels. We keep the stronger trace
distance P⁻⁶ through the continuity estimate, since only k,C,d ≤ P
are needed here. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
  {V : BallSystem G} {M : G → Matrix ι ι ℂ} {P C : ℝ}

namespace LabelData
variable (d : LabelData V M P C)
include d

theorem tiny : C * (1/P^5 + 1/P^50) ≤ 1/100 := by
  have p := d.pos
  have v : 1/P^50 ≤ 1/P^5 := one_div_le_one_div_of_le (by positivity) (d.scale (by decide))
  apply (mul_le_mul d.cu (add_le_add_right v (1/P^5)) (by positivity) p.le).trans
  field_simp
  linarith only [d.large,le_self_pow₀ d.one (by decide : (4:ℕ) ≠ 0)]

theorem tiny_k {k : ℝ} (hk : k ≤ P) : k * (1/P^5) ≤ 1/100 := by
  have p := d.pos
  apply (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 1/P^5)).trans
  field_simp
  linarith only [d.large,le_self_pow₀ d.one (by decide : (4:ℕ) ≠ 0)]

theorem tiny_twirl : 2 * (1/P^10) + 2 * (1/P^7) ≤ 1/P^5 := by
  have p := d.pos
  have t : 1/P^10 ≤ 1/P^7 := one_div_le_one_div_of_le (by positivity) (d.scale (by decide))
  have b : 4 * (1/P^7) ≤ 1/P^5 := by
    field_simp
    linarith only [d.large,le_self_pow₀ d.one (by decide : (2:ℕ) ≠ 0)]
  linarith only [t,b]

theorem continuity_scale : 0 < 1/P^6 ∧ 1/P^6 ≤ 1/P ∧ 1/P ≤ 1 := by
  have p := d.pos
  refine ⟨by positivity,one_div_le_one_div_of_le p
    (le_self_pow₀ d.one (by decide)),?_⟩
  exact one_div_le_one_div_of_le zero_lt_one d.one |>.trans_eq (by norm_num)

theorem tiny_prefix {m : ℝ} (hm : m ≤ P) : 2 * (2*m*(1/P^10)) ≤ 1/P^6 := by
  have p := d.pos
  have t : 4 * P ≤ P * P := mul_le_mul_of_nonneg_right (by linarith [d.large]) p.le
  field_simp
  linarith only [hm,t,d.scale (by decide : (2:ℕ) ≤ 4)]

theorem tiny_suffix {m : ℝ} (hm : m ≤ P) :
    2 * (8 * (1/P^10)) + 1/P^50 + 2 * (m*(1/P^10)) ≤ 1/P^6 := by
  have p := d.pos
  have v : 1/P^50 ≤ 1/P^10 := one_div_le_one_div_of_le (by positivity) (d.scale (by decide))
  have t : 20 * P ≤ P * P := mul_le_mul_of_nonneg_right (by linarith [d.large]) p.le
  apply (add_le_add_left (add_le_add_right v _) _).trans
  field_simp
  linarith only [hm,t,d.large,d.scale (by decide : (2:ℕ) ≤ 4)]

theorem entropy_error {k : ℝ} (hk : 2 ≤ k) (kp : k ≤ P) :
    2 * ((Fintype.card ι:ℝ)^3 + k * Fintype.card ι) * (1/P^6) *
      log (exp 1 / (1/P^6)) ≤ log k / (20*C) := by
  have p := d.pos
  have c : 0 < C := zero_lt_one.trans_le d.cl
  have lk : 1/2 ≤ log k := by
    apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 2) hk)
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [h]
  have b : log (exp 1 / (1/P^6)) ≤ 7*P := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_exp,one_div,Real.log_inv,
      Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos p,p]
  have a : (Fintype.card ι:ℝ)^3 + k * Fintype.card ι ≤ 2 * P^3 := by
    have q : k * (Fintype.card ι:ℝ) ≤ P * P :=
      mul_le_mul kp d.dim (by positivity) p.le
    linarith only [pow_le_pow_left₀ (by positivity) d.dim 3,q,d.scale (by decide : (2:ℕ) ≤ 3)]
  have kp' : 0 ≤ k := by linarith
  apply (mul_le_mul_of_nonneg_left b (by positivity :
    0 ≤ 2 * ((Fintype.card ι:ℝ)^3 + k * Fintype.card ι) * (1/P^6))).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) (by positivity)).trans
  apply le_trans _ (div_le_div_of_nonneg_right lk (by positivity))
  have t : 1120*P ≤ P*P := mul_le_mul_of_nonneg_right (by linarith [d.large]) p.le
  field_simp
  linarith only [t,d.cu]

end LabelData
end BabaiDiameter.LogLog.Quantum
