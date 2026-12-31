import BabaiDiameter.LogLog.PackingTableTranslate
import BabaiDiameter.LogLog.PackingTableRates

/-! The common smoothing window in a dilated subgroup of a stalled stage. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

namespace Tables

variable {s : Scales} {x : Stage s} {a : ℝ} {cut : Cutoff s.a.A s.P}
    (b : Rates s) (ap : 0 ≤ a) (H : Subgroup x.f.Q) [Fintype H]

theorem radius (fit : a ≤ (s.R:ℝ)^(0.08:ℝ)) : a ≤ s.R :=
  fit.trans ((rpow_le_rpow_of_exponent_le s.R1
    (by norm_num : (0.08:ℝ) ≤ 1)).trans_eq (rpow_one _))

theorem within (fit : a ≤ (s.R:ℝ)^(0.08:ℝ)) :
    a*(s.R:ℝ)^(0.009:ℝ) ≤ s.R := by
  have p := rpow_pos_of_pos s.Rp (0.009:ℝ)
  refine (mul_le_mul_of_nonneg_right fit p.le).trans ?_
  rw [←rpow_add s.Rp]
  exact (rpow_le_rpow_of_exponent_le s.R1 (by norm_num : (0.08:ℝ)+0.009 ≤ 1)).trans_eq
    (rpow_one _)

theorem window {t : ℝ} (le : t ≤ b.T^100) {z : H}
    (mem : z ∈ ((x.balls.dilate ap).restrict H).sets t) :
    z.val ∈ x.balls.sets (a*(s.R:ℝ)^(0.009:ℝ)) := by
  rw [mul_comm a]
  exact x.balls.mono (mul_le_mul_of_nonneg_right (le.trans b.high) ap)
    ((x.balls.dilate ap).mem_restrict.mp mem)

theorem short (w : World s) (st : x.Stalled cut s.count)
    (fit : a ≤ (s.R:ℝ)^(0.08:ℝ)) :
    ShortChains (((x.balls.dilate ap).restrict H).sets (10*b.r):Set H) s.count := by
  apply chains _ _ (w.chains.2 x.f)
  intro g hg
  have h := x.short cut st.ready ((within fit).trans s.RU)
    (window b ap H b.test hg)
  exact x.f.V.mono ((Internal.short s).trans (pow_le_pow_right₀ s.P1 (by decide))) h

theorem Rates.gap_le {δ : ℝ} (lo : 1/s.W^2 ≤ δ) : 1/b.k^2 ≤ δ :=
  (one_div_le_one_div_of_le (pow_pos s.Wp _) b.gap).trans lo

theorem Rates.test_gap {δ : ℝ} (lo : 1/s.W^2 ≤ δ) : 1/(4*b.k^2) ≤ δ/3 := by
  have p := b.kp
  have h := b.gap_le lo
  rw [div_le_iff₀ (by positivity)] at h
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [h]

theorem Rates.relax {n : ℕ} (le : n ≤ s.count+1) : (n:ℝ) ≤ b.k := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr le
  rw [Nat.cast_succ] at h
  exact h.trans b.count

end Tables
end BabaiDiameter.LogLog.Packing
