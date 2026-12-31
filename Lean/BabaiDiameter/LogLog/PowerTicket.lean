import BabaiDiameter.LogLog.CentralStep

/-! Choosing a length of the list of powers from the logarithmic loss. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Powers
variable {r : Rates s} {f g v : ℝ} {k : ℕ}

structure Ticket (r : Rates s) (f g v : ℝ) (k : ℕ) : Prop extends Size r k where
  fp : 0 < f
  gp : 0 < g
  cheap : fee f (g/2) ≤ r.A*log k
  big : 10^30 ≤ (k:ℝ)
  room : (k:ℝ)^10000 ≤ v
  small : g ≤ f/(k:ℝ)^400

theorem buy (r : Rates s) (fp : 0 < f) (gp : 0 < g) (v1 : 1 ≤ v) (vp : v ≤ s.P)
    (lower : f/v^2 ≤ g) (price : r.A < fee f (g/2)) :
    ∃ k, Ticket r f g v k := by
  let b := log f-log (g/2)
  have huge := r.big (by decide : 40 ≤ 600)
  have bp : r.A < 1+b := by
    unfold fee at price
    rcases max_choice (log f-log (g/2)) 0 with e|e <;> rw [e] at price
    · exact price
    · linarith only [price,r.high]
  let k := rounded (b/10^6)
  have pos : 0 < (k:ℝ) := rounded_pos _
  have lo : b/10^6 ≤ log k := rounded_lo _
  have hi : log k ≤ 2*(b/10^6) :=
    rounded_double (by linarith only [bp,huge])
  have big : 10^30 ≤ (k:ℝ) := by linarith only [lo,bp,huge,log_le_sub_one_of_pos pos]
  have k1 : 1 ≤ (k:ℝ) := by linarith only [big]
  have vpos := zero_lt_one.trans_le v1
  have eq : b = log f-log g+log 2 := by unfold b; rw [log_div gp.ne' (by norm_num)]; ring
  have bound := log_le_log (div_pos fp (sq_pos_of_pos vpos)) lower
  rw [log_div fp.ne' (pow_pos vpos _).ne',log_pow] at bound
  push_cast at bound
  have room : (k:ℝ)^10000 ≤ v := by
    rw [← log_le_log_iff (pow_pos pos _) vpos,log_pow]
    push_cast
    linarith only [hi,bound,eq,log_two_lt_d9,bp,huge]
  refine ⟨k,⟨⟨?_,?_,?_⟩,fp,gp,?_,big,room,?_⟩⟩
  · exact_mod_cast (by linarith only [big] : 2 ≤ (k:ℝ))
  · exact ((le_self_pow₀ k1 (by decide)).trans room).trans vp
  · linarith only [lo,bp,huge]
  · have mul := mul_le_mul_of_nonneg_right huge (log_nonneg k1)
    unfold fee
    rw [max_eq_left (show 0 ≤ b by linarith only [bp,huge])]
    change 1+b ≤ _
    linarith only [lo,bp,huge,mul]
  rw [← log_le_log_iff gp (div_pos fp (pow_pos pos _)),
    log_div fp.ne' (pow_pos pos _).ne',log_pow]
  push_cast
  linarith only [hi,eq,log_two_lt_d9,bp,huge]

end Powers
end BabaiDiameter.LogLog
