import BabaiDiameter.LogLog.QuantumQuotientRounded

/-! Transfer of the absolute trace gap and of tests against a flat state. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

open scoped Classical

namespace QuotientData

variable {s : Scales} {f : Frame s} {I : Type} [Fintype I] [DecidableEq I]
  {M : s.a.G → Matrix I I ℂ}

namespace Rounded

variable {J : Type} [Fintype J] [DecidableEq J] {d : QuotientData f M} (e : Rounded d J)
  [Nonempty I] {N : f.Q → Matrix J J ℂ}
  (near : ∀ a ∈ (s.original.restrict f.H).sets ((s.P:ℝ)^100000),
    (action f M a * e.W - e.W * N (f.view.q a)).opNorm ≤ 13*(1/(s.P:ℝ)^40000))

include e near in
theorem gap : Gap (f.V.sets ((s.P:ℝ)^100000)) (1/10^244) N := by
  intro x hx hx1
  obtain ⟨a,ha,rfl⟩ := (e.corner.image x).mp hx
  have h := e.corner.short ha
  have tr := rounding_trace d.state e.proj e.marg e.rank e.span _ (d.unit h)
  have strict := (d.estimates a h).2.2 hx1
  apply (e.corner.trace_estimate near ha).trans
  apply (add_le_add_left (tr.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left strict (Nat.cast_nonneg _)) _)) _).trans
  rw [Nat.cast_pow,Fintype.card_prod,Nat.cast_mul]
  exact QuotientBounds.trace d.base.large d.lo e.deficiency e.upper

include e near in
theorem transfer [Nonempty J]
    (hN : LocalModel (f.V.sets ((s.P:ℝ)^100000)) (1/(s.P:ℝ)^20000) N)
    (C : ℝ) (hc : 0 ≤ C) (ω : Matrix J J ℂ) (state : State ω)
    (flat : ω ≤ (C/(Fintype.card J:ℝ)) • 1) :
    ∃ σ, State σ ∧ σ ≤ (2*C) • choi (d.τ.map M) ∧
      ∀ w : List f.H, (w.length:ℝ) ≤ (s.P:ℝ)^1000 →
        (∀ x ∈ w, x.val ∈ s.original.sets ((s.P:ℝ)^1000)) →
        ‖(σ * (w.map fun x => sharp (M x.val)).prod).trace -
          (ω * N (f.view.q w.prod)).trace‖ ≤ 2*w.length/(s.P:ℝ)^20000 := by
  obtain ⟨hs,dom,pair⟩ := rounding_state d.state e.marg e.iso e.span state hc flat e.lower
  refine ⟨leftMarginal (e.W * ω * e.Wᴴ),hs,dom,?_⟩
  intro w hw letters
  have p := s.Pp
  have prod : (w.length:ℝ)*(s.P:ℝ)^1000 ≤ (s.P:ℝ)^100000 := by
    apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (s.P:ℝ)^1000)).trans
    rw [← pow_add]
    exact d.base.base.scale (by decide)
  have err := (QuotientBounds.errors d.base.large).2.2.trans
    (one_div_le_one_div_of_le (by positivity : 0 < (s.P:ℝ)^20000) (d.base.base.scale (by decide)))
  have test := e.corner.word hN near err w (by positivity) prod
    (fun x hx => s.original.mem_restrict.mpr (letters x hx))
  rw [pair,copies_prod]
  apply (QuotientCorner.coeff state test).trans_eq
  rw [← mul_div_assoc,mul_one]

end Rounded
end QuotientData
end BabaiDiameter.LogLog.Quantum
