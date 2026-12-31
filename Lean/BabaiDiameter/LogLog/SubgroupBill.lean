import BabaiDiameter.LogLog.World
import BabaiDiameter.LogLog.CommLayers
import BabaiDiameter.LogLog.QuantumCount

/-! Subgroup charges can originate at an intermediate frame. Only
the original subgroups are used to order the extracted certificate pairs. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical

variable {s : Scales}

theorem Scales.Wten (s : Scales) : s.W^10 ≤ s.a.Y :=
  (le_mul_of_one_le_left (pow_nonneg s.Wp.le 10)
    (by norm_num : (1:ℝ) ≤ 1200000)).trans (Mother.copies_fit s)

namespace World
variable (w : World s)

def certBill (s : Scales) : Bill s := fun f g c =>
  c ≤ 10*s.ℓ ∧ ∃ h : Frame s, h.H ≤ f.H ∧ g.H ≤ h.H ∧ Certificate h g

include w

theorem count_P : (s.count:ℝ) ≤ s.P :=
  w.count_small.trans ((pow_le_pow_right₀ s.W1 (by decide)).trans (s.Wten.trans s.Y_bound))

theorem certBound : (certBill s).Bounded s.count (10*10^250*s.W) := by
  intro n short f g c order bills
  choose h upper lower cert using fun i => (bills i).2
  have o : Ordered h g := fun i j ij => (upper j).trans (order i j ij)
  obtain ⟨L,setup,pair⟩ := ordered_residuals w.e w.ready.lifts h g o lower cert
  have nl := (Nat.cast_le.mpr short.le).trans w.count_P
  have b := Quantum.commuting_count w.large w.d nl L setup pair
  calc
    ∑ i, c i ≤ ∑ _i : Fin n, 10*s.ℓ := Finset.sum_le_sum (fun i _ => (bills i).1)
    _ = 10*((n:ℝ)*s.ℓ) := by simp only [Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]; ring
    _ ≤ 10*10^250*s.W := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b (by norm_num)

theorem certificate_loss {x y : Stage s} (pos : 0 < x.b)
    (retain : x.b/(4*(s.count:ℝ)^3) ≤ y.b) : x.charge y ≤ 10*s.ℓ := by
  have mp : 0 < (s.count:ℝ) := Nat.cast_pos.mpr s.count_pos
  have den : 0 < 4*(s.count:ℝ)^3 := by positivity
  have h := log_le_log (div_pos pos den) retain
  rw [log_div pos.ne' den.ne',log_mul (by norm_num) (by positivity),log_pow] at h
  push_cast at h
  rw [Stage.charge,← le_sub_iff_add_le',max_le_iff]
  constructor <;> linarith only [h,w.log_count,s.ℓ_large,log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 4)]

theorem cert_step {x y : Stage s} {h : Frame s} (pos : 0 < x.b)
    (retain : x.b/(4*(s.count:ℝ)^3) ≤ y.b)
    (up : h.H ≤ x.f.H) (lo : y.f.H ≤ h.H) (cert : Certificate h y.f) :
    x.f.Strict y.f ∧ certBill s x.f y.f (x.charge y) := by
  obtain ⟨a,ha,b,hb,d,bad,post⟩ := cert.strict lo w.e w.ready.lifts
  exact ⟨⟨a,ha,b,hb,residual_mono s.B up d,bad,post⟩,
    w.certificate_loss pos retain,h,up,lo,cert⟩

end World
end BabaiDiameter.LogLog
