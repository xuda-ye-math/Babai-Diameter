import BabaiDiameter.LogLog.SlenderTableBound

/-! Transfer the commuting bound to the rescaled difference subgroup. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

namespace Slender

variable {s : Scales} (b : Tables.Rates s)

theorem margin : 10*b.r ≤ (s.R:ℝ)^(0.001:ℝ) := by
  have p : 0 < b.T := by linarith only [b.top]
  have h := log_le_log (pow_pos p _) b.high
  rw [log_pow,Nat.cast_ofNat,log_rpow s.Rp] at h
  refine (show 10*b.r ≤ b.T by linarith only [b.fit',b.rp]).trans ?_
  rw [← log_le_log_iff p (rpow_pos_of_pos s.Rp _),log_rpow s.Rp]
  have l := log_nonneg s.R1
  linarith only [h,l]

theorem fits :
    10*b.r*(s.R:ℝ)^(0.003:ℝ) ≤ (s.R:ℝ)^(0.004:ℝ) := by
  refine (mul_le_mul_of_nonneg_right (margin b)
    (rpow_pos_of_pos s.Rp (0.003:ℝ)).le).trans_eq ?_
  rw [←rpow_add s.Rp,show (0.001:ℝ)+0.003 = 0.004 by norm_num]

theorem restrict {G : Type} [Group G] {V : BallSystem G} {c : ℝ}
    (limit : Limit V ((s.R:ℝ)^(0.004:ℝ)) c) (H : Subgroup G) [Fintype H]
    (ap : 0 ≤ (s.R:ℝ)^(0.003:ℝ)) :
    Limit ((V.dilate ap).restrict H) (10*b.r) c := by
  intro D ne sub comm
  rw [←Finset.card_image_of_injective D H.subtype_injective]
  refine limit _ (ne.image _) ?_ ?_
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact V.mono (fits b) ((V.dilate ap).mem_restrict.mp (sub hy))
  intro a ha d hd
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hd
  exact (comm x hx y hy).map H.subtype

end Slender
end BabaiDiameter.LogLog.Packing
