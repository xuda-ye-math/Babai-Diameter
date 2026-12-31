import BabaiDiameter.LogLog.Exclude
import BabaiDiameter.LogLog.Chains

/-! A sharper size estimate for a reduced quotient. The logarithm of
the visible weight contributes only a logarithmic factor in W. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical commutatorElement

namespace Sparse

theorem quotient_bound {s : Scales} {u : ℕ} {H : ℝ} (eb : (u:ℝ) ≤ s.q) (hn : 0 ≤ H)
    (bound : H ≤ s.ℓ^4*s.W^2) : (1+3*(u:ℝ))*1000*H*log (2+H) ≤ s.ℓ^10*s.W^2 := by
  have coeff : (1+3*(u:ℝ))*1000 ≤ s.ℓ^2 := by
    nlinarith only [eb.trans s.q_le,s.ℓ_large]
  have width : 2+H ≤ s.W^3 := by
    have le : s.ℓ^4+2 ≤ s.W := by
      apply le_trans _ (s.ℓpow (n:=5) (by decide))
      linarith only [one_le_pow₀ (n:=4) s.ℓ1,
        mul_le_mul_of_nonneg_right s.ℓ_large (pow_nonneg s.ℓp.le 4)]
    linarith only [bound,one_le_pow₀ (n:=2) s.W1,mul_le_mul_of_nonneg_right le (sq_nonneg s.W)]
  have size : log (2+H) ≤ s.ℓ^2 := by
    apply (log_le_log (by positivity) width).trans
    rw [log_pow,s.logW]
    push_cast
    nlinarith only [s.ℓ_large]
  calc
    _ ≤ s.ℓ^2*(s.ℓ^4*s.W^2)*s.ℓ^2 :=
      mul_le_mul (mul_le_mul coeff bound hn (sq_nonneg _)) size
        (log_nonneg (by linarith only [hn])) (by positivity)
    _ = s.ℓ^8*s.W^2 := by ring
    _ ≤ s.ℓ^10*s.W^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s.ℓ1 (by decide)) (sq_nonneg _)

end Sparse

variable {s : Scales} {e : Estimates} {f : Frame s} {I : Type} [Fintype I] [DecidableEq I]
  {M : f.Q → Matrix I I ℂ}

theorem radical_size (ready : Exclude.Ready e s) (data : Exclude.Data s f.V M)
    (J : Subgroup f.Q) (sm : Small s.B J) (ctl : Controlled f.V ((s.P:ℝ)^35) J) :
    ∃ R : Subgroup J, ∃ _ : R.Normal, Group.IsSolvable R ∧ Socle.Reduced (J ⧸ R) ∧
      log (Nat.card (J ⧸ R)) ≤ s.ℓ^10*s.W^2 := by
  let : Fintype J := Fintype.ofFinite _
  let : Nonempty I := data.chart.model.dimension
  obtain ⟨R,n,sol,red,_,_⟩ := data.quotient ready J (.inl ⟨sm,ctl⟩)
  let φ := QuotientGroup.mk' R
  have onto : Function.Surjective φ := QuotientGroup.mk'_surjective R
  have : Group.IsSolvable φ.ker := (QuotientGroup.ker_mk' R).symm ▸ sol
  have small := (small_top.mpr sm).onto φ onto
  rw [s.B_eq] at small
  have gen := Retention.restrict_gen ctl (by positivity) data.size
  have lifts : ∀ z ∈ Socle.soc (J ⧸ R),
      ∃ y ∈ (f.V.restrict J).sets ((s.P:ℝ)^50), φ y = z := by
    intro z hz
    obtain ⟨y,hy,eq⟩ := (e.generate s.Y2 gen).2 φ onto red small z hz
    have le : (s.P:ℝ)^35 * (s.a.Y:ℝ)^e.n ≤ (s.P:ℝ)^50 := by
      apply (mul_le_mul_of_nonneg_left (s.Y_power (ready.lifts.trans s.q_le))
        (by positivity)).trans
      rw [← pow_succ]
      exact pow_le_pow_right₀ s.P1 (by decide)
    exact ⟨y,(f.V.restrict J).mono le hy,eq⟩
  have a := data.restrict J
  have le := le_self_pow₀ s.P1 (by decide : (3:ℕ) ≠ 0)
  have cost := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
    (Length.total_mono (Layers.card_log _) a.size)).trans ((Exclude.cap s).trans le)
  have dg : (Fintype.card I:ℝ) ≤ 10^5*(Fintype.card I:ℝ) := by
    linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]
  obtain ⟨H,nn,w,lo,hi⟩ := radical_bound e a.chart (a.size.trans (s.Y_bound.trans le))
    a.gap φ onto red lifts cost
  have wt := s.radical_weight ready.degree (Nat.one_le_cast.mpr Fintype.card_pos) dg a.dim w
  exact ⟨R,n,sol,red,lo.trans (hi.trans (Sparse.quotient_bound ready.outer nn wt))⟩

end BabaiDiameter.LogLog
