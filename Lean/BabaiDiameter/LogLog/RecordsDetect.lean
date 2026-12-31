import BabaiDiameter.LogLog.RecordsBounds

/-! Inverse conjugators from the orbit test detect all differences of
words of length at most six. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Records
open Real Vtlean.NonVN
open scoped Classical

variable {G Y : Type} [Group G] {s : Scales} {f : Frame s}
  {m : ℕ} {σ : ℝ}

theorem turn {x z g : G} (h : Commute (g*x*g⁻¹) z) : Commute x (g⁻¹*z*g) := by
  simpa only [MulAut.conj_apply,inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
    using h.map (MulAut.conj g⁻¹)

theorem back {x z g : G} (h : Commute x (g⁻¹*z*g)) : Commute (g*x*g⁻¹) z := by
  simpa [MulAut.conj_apply,mul_assoc] using h.map (MulAut.conj g)

variable {A T : Finset f.Q} (d : Data s f m A T σ)
include d

theorem Data.detect (z : f.Q) (mem : z ∈ Subgroup.closure (A:Set f.Q)) (nz : z ≠ 1)
    (sz : z ∈ f.V.sets ((s.P:ℝ)^6)) :
    ∃ D : Finset f.Q, D ⊆ ball A (m:ℝ) ∧ D.card ≤ m ∧
      ∀ x ∈ ball A 12, (∀ g ∈ D, Commute (g*x*g⁻¹) z) → x = 1 := by
  have large := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
    (by decide : 400 ≤ 600)).trans d.large
  have letters := d.short.trans (f.V.mono ((le_mul_of_one_le_left
    (zero_le_one.trans s.short_one) (by norm_num : (1:ℝ) ≤ 12)).trans (word_limit s)))
  have seed := f.V.mono (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 60)) sz
  obtain ⟨F,sub,num,extend⟩ := orbit large d.mp d.length d.chains f A z letters seed
  refine ⟨F.image Inv.inv,?_,Finset.card_image_le.trans num.le,?_⟩
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hg
    exact mem_ball_inv (sub hu)
  intro x hx pass
  by_contra ne
  have cost := f.V.mono (word_limit s) (f.V.words
    (zero_le_one.trans s.short_one) (by norm_num) d.short hx)
  have cover := ball_mono (S:=A)
    (by linarith only [Nat.cast_nonneg (α:=ℝ) m] : 12 ≤ 4*(m:ℝ)+12) hx
  apply d.nodis _ cover ne z mem nz sz
  have all (g : f.Q) (hg : g ∈ F) : Commute x (g*z*g⁻¹) := by
    have h := turn (pass _ (Finset.mem_image_of_mem Inv.inv hg))
    rwa [inv_inv] at h
  intro g hg
  apply back
  simpa only [inv_inv] using extend x cost all g⁻¹ (Subgroup.inv_mem _ hg)

end BabaiDiameter.LogLog.Records
