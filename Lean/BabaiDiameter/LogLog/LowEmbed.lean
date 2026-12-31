import BabaiDiameter.LogLog.LowTicket
import BabaiDiameter.LogLog.SegmentEmbed

/-! Testing orders in the exact ambient representation. -/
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

namespace Success
variable (z : Success x) (p : Ticket r x.b g (weight x) k)

open scoped ComplexOrder MatrixOrder

set_option maxRecDepth 8192 in
include p in
theorem available (h : Low x) (u : Span s s.J) (V : BallSystem x.f.Q)
    (short : V.sets ((k:ℝ)^300) ⊆ ball x.A (L s.J))
    (ρ : Matrix z.l.I z.l.I ℂ) (state : ρ ∈ states z.l.I)
    (bound : ρ.opNorm ≤ r.d.C/z.l.dim)
    (coeff : maxCoeff z.l.N (V.sets ((k:ℝ)^300)) ρ ≤ 2*exp (-(Ticket.width k))) :
    Orders.Available V k x.b := by
  have st : Quantum.State ρ := state
  obtain ⟨J,f,d,U,W,iso,op⟩ := z.lift.mono (short.trans (z.fits u le_rfl)) (precise p h u)
  obtain ⟨proj,rank,good,supp,norm,tests⟩ := Bridge.embed U.rep W iso z.l.N ρ st
    (fun y hy => Bridge.root_op ρ st _ (op y hy))
  have cost : z.l.dim * (W*ρ*Wᴴ).opNorm ≤ r.d.C := by
    rw [mul_comm]
    exact (le_div_iff₀ z.l.dp).mp (norm.trans bound)
  refine Orders.extract V U.rep U.unitary _ _ proj good supp
    (Nat.cast_le.mpr rank.le) (Nat.one_le_cast.mpr (Nat.cast_pos.mp z.l.dp))
    p.big r.d.one cost (z.dim_cost p h) (log_cost p) (fun y hy => (tests y hy).1) ?_

  intro y hy ny
  refine le_trans ?_ (trace_error p)
  refine (norm_le_norm_sub_add _ (trace (ρ*z.l.N y))).trans (add_le_add (tests y hy).2.1 ?_)
  exact (le_maxCoeff hy ny).trans coeff

end Success
end Low
end BabaiDiameter.LogLog
