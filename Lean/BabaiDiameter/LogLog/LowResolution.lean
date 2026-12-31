import BabaiDiameter.LogLog.LowPayment

/-! Resolution of a stalled stage below the large-table threshold. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}
variable {w : World s} {r : Rates s} {M : ℝ}
open Screen Powers
variable {a b c g : ℝ} {k : ℕ}

variable {cut : Cutoff s.a.A s.P}

set_option maxRecDepth 8192 in
theorem resolve (h : Low x) (p : Funds w r) (ready : x.Ready cut) : r.Resolves w cut x := by
  rcases h.alternative p ready with done|ok
  · exact done
  obtain ⟨z⟩ := ok
  let v := weight x
  have hi : v ≤ 2*s.q*s.ℓ := by
    change log x.b ≤ _
    linarith only [h.bsize,mul_pos s.qp s.ℓp]
  obtain ⟨a,one,fit,short,top,y,hy,ny,best,thin⟩ := grid (narrow w) h (h.whigh w) hi
  let c := v^10*a
  have ap := zero_lt_one.trans_le one
  have ac : a ≤ c := le_mul_of_one_le_left ap.le (one_le_pow₀ h.one_weight)
  have cp := ap.trans_le ac
  have mid : c ≤ v^600*a :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_weight (by decide)) ap.le
  have room : v^310*c ≤ v^600*a := by
    unfold c
    rw [←mul_assoc,←pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_weight (by decide)) ap.le
  have low := h.detect w r z one (mid.trans fit)
    ((volume_mono (wordBalls x.A) cp.le mid).trans top) best
  have large := (div_pos h.bp (mul_pos r.pos h.wpos)).trans_le low

  exact r.intersect w ready (wordBalls x.A) cp.le
    ((ball_mono (mid.trans short)).trans (x.words s.Rp.le)) hy ny
    (div_pos large (by norm_num)) (h.retain p z (mid.trans fit) low)
    (h.payment w r z ready (one.trans ac) room fit short
      (top.trans (add_le_add (volume_mono (wordBalls x.A) ap.le ac) le_rfl)) thin y hy ny low)

end Low
end BabaiDiameter.LogLog
