import BabaiDiameter.LogLog.QuantumQuotientAction

/-! Descend the amplification through the centralizer. The commutator
and kernel estimates use different properties of the same projection. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

open scoped Classical

namespace QuotientData

variable {s : Scales} {f : Frame s} {I : Type} [Fintype I] [DecidableEq I]
  {M : s.a.G → Matrix I I ℂ}

structure Rounded (d : QuotientData f M) (J : Type) [Fintype J] [DecidableEq J] where
  E : Matrix (space I) (space I) ℂ
  proj : IsStarProjection E
  marg : leftMarginal E ≤ (((Fintype.card I)^6:ℕ):ℝ) • choi (d.τ.map M)
  rank : (Fintype.card I)^6 ≤ E.rank + 2*Fintype.card (I × I)
  bound : E.rank ≤ (Fintype.card I)^6
  comm : ∀ L : Matrix (I × I) (I × I) ℂ, L ∈ unitaryGroup (I × I) ℂ →
    (E * copies (Fintype.card I^6) L - copies (Fintype.card I^6) L * E).opNorm ≤
      20 * (((Fintype.card I)^6:ℕ):ℝ) * Fintype.card (I × I) *
        (L * choi (d.τ.map M) * Lᴴ - choi (d.τ.map M)).traceNorm
  size : Fintype.card J = E.rank
  W : Matrix (space I) J ℂ
  iso : Wᴴ * W = 1
  span : W * Wᴴ = E

namespace Rounded

variable {J : Type} [Fintype J] [DecidableEq J] {d : QuotientData f M} (e : Rounded d J)

include e in
theorem deficiency : (Fintype.card I)^6 ≤ Fintype.card J + 2*(Fintype.card I*Fintype.card I) := by
  rw [e.size,← Fintype.card_prod]
  exact e.rank

include e in
theorem lower : (Fintype.card I)^6 ≤ 2*Fintype.card J :=
  QuotientBounds.rank d.lo e.deficiency

include e in
theorem upper : Fintype.card J ≤ (Fintype.card I)^6 :=
  e.size.le.trans e.bound

include e in
theorem nonempty [Nonempty I] : Nonempty J := by
  have b : 0 < 2*Fintype.card J := lt_of_lt_of_le (by positivity) e.lower
  exact Fintype.card_pos_iff.mp (by omega)

theorem commutator {a : f.H} (ha : a ∈ (s.original.restrict f.H).sets (3*(s.P:ℝ)^100000)) :
    (e.E * action f M a - action f M a * e.E).opNorm ≤ 1/(s.P:ℝ)^40000 := by
  apply (e.comm _ (d.unit ha)).trans
  apply (mul_le_mul_of_nonneg_left (d.estimates a ha).1 (by positivity)).trans
  rw [Fintype.card_prod,Nat.cast_mul,Nat.cast_pow]
  exact QuotientBounds.commutator d.base.large d.dim (by linarith only [hundred_le d.lo])

theorem kernel {a : f.H} (ha : a ∈ (s.original.restrict f.H).sets (3*(s.P:ℝ)^100000))
    (hq : f.view.q a = 1) :
    ((action f M a - 1) * e.W).opNorm ≤ 1/(s.P:ℝ)^40000 := by
  have p := s.Pp
  apply le_of_sq_le_sq _ (by positivity)
  apply (rounding_kernel e.marg e.span (sharp (M a.val))).trans
  apply (mul_le_mul_of_nonneg_left ((d.estimates a ha).2.1 hq) (Nat.cast_nonneg _)).trans
  rw [Nat.cast_pow]
  exact QuotientBounds.kernel d.base.large d.dim (by linarith only [hundred_le d.lo])

theorem corner [Nonempty I] :
    QuotientCorner (s.original.restrict f.H) f.view.q (f.V.sets ((s.P:ℝ)^100000))
      (action f M) e.W ((s.P:ℝ)^100000) (1/(s.P:ℝ)^40000) where
  radius := by positivity
  model := d.amplified
  iso := e.iso
  image x := by
    rw [View.mem_balls]
    simp only [BallSystem.mem_restrict]
  error a ha := by
    have h := (s.original.restrict f.H).mono
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 3)) ha
    exact corner_error e.iso e.span _ (e.commutator h)
  kernel _ ha := e.kernel ha

end Rounded
end QuotientData
end BabaiDiameter.LogLog.Quantum
