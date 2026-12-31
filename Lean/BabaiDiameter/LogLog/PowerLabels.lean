import BabaiDiameter.LogLog.PowerBill

/-! The detector at scale ten times the logarithm of the order
makes a uniform list of short labels distinguishable. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

open scoped ComplexOrder MatrixOrder
namespace Powers

variable {r : Rates s} {k : ℕ}

structure Size (r : Rates s) (k : ℕ) : Prop where
  low : 2 ≤ k
  high : (k:ℝ) ≤ s.P
  many : r.A/10^12 ≤ log k

def height (k : ℕ) := 10 * log k

namespace Size
variable (h : Size r k)
include h

theorem kw : r.d.K ≤ height k := by
  unfold height
  linarith only [r.ka,h.many,r.pos]

theorem wp : 1000 ≤ height k := r.d.large.trans h.kw

theorem sq : 100*(2*r.d.C) ≤ Real.sqrt k := by
  have small : 100*(2*r.d.C) ≤ log k/2 := by linarith only [r.ca,h.many,r.pos]
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.low)
  apply small.trans
  rw [← log_sqrt kp.le]
  exact (log_le_sub_one_of_pos (sqrt_pos.mpr kp)).trans (sub_le_self _ zero_le_one)

theorem tolerance : 1/(s.P:ℝ)^20000 ≤ exp (-(50*height k)) := by
  have pos : 0 < (k:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.low)
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (exp_pos _)
  rw [← log_le_log_iff (exp_pos _) (pow_pos (pos.trans_le h.high) _),log_exp,log_pow,height]
  push_cast
  linarith only [log_le_log pos h.high,log_nonneg s.P1]

theorem coefficient : 2*exp (-(height k)) ≤ 1/(2*k:ℝ) := by
  have two : (2:ℝ) ≤ k := by exact_mod_cast h.low
  have kp : 0 < (k:ℝ) := by linarith only [two]
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity),one_mul,
    ← log_le_log_iff (by positivity) (exp_pos _),log_mul (by norm_num) (by positivity),
    log_mul (by norm_num) kp.ne',log_exp,height]
  linarith only [log_le_log (by norm_num) two,log_nonneg (one_le_two.trans two)]

end Size

theorem labels (w : World s) {f g : Frame s} (sub : g.H ≤ f.H)
    (V : BallSystem f.Q) {R H : ℝ} (choice : Screen.Choice r.d V (height k) H R)
    (short : V.sets R ⊆ f.V.sets ((s.P:ℝ)^100))
    (thin : Screen.Thin V R (H/(r.d.K*height k)))
    (h : Size r k) (x : Fin k → f.Q) (inj : Function.Injective x)
    (sm : ∀ i, x i ∈ V.sets (1/10))
    (pool : ∀ z ∈ V.sets 2, z ≠ 1 →
      (k:ℝ)^3 * (((V.sets 2).filter (fun t => Commute t z)).card:ℝ) < (V.sets (1/10)).card)
    (comm : ∀ i (u : f.H), u.val ∈ g.H → Commute (x i) (f.view.q u))
    {c : ℝ} (cost : c ≤ r.A*log k) : r.powerBill w f g c := by
  have le : 2 ≤ R := by linarith only [choice.T.outer]
  have sub' := short.trans (f.V.mono (pow_le_pow_right₀ s.P1 (by decide : 100 ≤ 100000)))
  have localM := (w.q f).localModel.restrict sub' (V.one (by linarith only [le]))
    (fun _ h' => V.inv h') le_rfl

  have small := (w.q f).gap.mono ((V.mono le).trans sub') le_rfl
  have err : 1/(s.P:ℝ)^20000 ≤ 3 :=
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ s.P1)).trans (by norm_num)
  obtain ⟨ω,st,op,coef⟩ := choice.flat (Screen.Model.of_local localM h.tolerance err) small thin
  obtain ⟨p,hp,dp,eq,lift⟩ := Quantum.supply w.large w.d.M w.d.model f (w.q f) V
    ((V.mono le).trans short) h.low h.high x inj sm pool r.d.one h.sq ω st
    ((st.1.opNorm_le_iff_le_smul_one ((opNorm_nonneg _).trans op)).mp op)
    (fun _ hz nz => (le_maxCoeff hz nz).trans (coef.trans h.coefficient))
  refine ⟨p,⟨hp,dp⟩,sub,cost.trans_eq (congrArg (fun i : ℕ => r.A * log i) eq.symm),?_⟩
  intro a
  obtain ⟨b,i,hb,e⟩ := lift a
  exact ⟨b,hb,fun u hu => e.symm ▸ comm i u hu⟩

end Powers
end BabaiDiameter.LogLog
