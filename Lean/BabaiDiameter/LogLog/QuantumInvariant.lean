import BabaiDiameter.LogLog.QuantumInvariantLift

/-! A low-rank almost invariant state preserving displacement, after
adjoining one trivial coordinate. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

open Stationary in
theorem invariant {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (V : BallSystem G) (U : G →* Matrix ι ι ℂ) (uni : ∀ x, U x ∈ unitaryGroup ι ℂ)
    (E σ : Matrix ι ι ℂ) (proj : IsStarProjection E) (st : State σ) (supp : E*σ = σ)
    {d T δ : ℝ} (rank : (E.rank:ℝ) ≤ d) (dp : 1 ≤ d) (big : 10^30 ≤ T)
    (size : log (4*d) ≤ T) (gap : 1/T ≤ δ) (small : δ ≤ 1)
    (leak : ∀ x ∈ V.sets (T^100), ((1-E)*U x*CFC.sqrt σ).frobeniusNorm ≤ 1/T^100)
    (move : ∀ x ∈ V.sets (T^100), x ≠ 1 → δ ≤ ((U x-1)*CFC.sqrt σ).frobeniusNorm) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (A : G →* Matrix J J ℂ) (ρ : Matrix J J ℂ),
      (∀ x, A x ∈ unitaryGroup J ℂ) ∧ State ρ ∧ (ρ.rank:ℝ) ≤ 2*d ∧
      (∀ x ∈ V.sets T, (CFC.sqrt ρ*A x-A x*CFC.sqrt ρ).frobeniusNorm ≤ 1/T) ∧
      (∀ x ∈ V.sets T, (A x*ρ*(A x)ᴴ-ρ).traceNorm ≤ 1/T) ∧
      ∀ x ∈ V.sets T, x ≠ 1 → δ/3 ≤ ((A x-1)*CFC.sqrt ρ).frobeniusNorm := by
  have tp : 0 < T := by linarith only [big]
  have p : 0 ≤ δ := le_trans (by positivity : 0 ≤ 1/T) gap
  have a : 1 ≤ 2*d := by linarith only [dp]
  have b : log (2*(2*d)) ≤ T := by rw [show 2*(2*d) = 4*d by ring]; exact size
  let A := padHom U
  have au (x : G) : A x ∈ unitaryGroup (ι ⊕ Unit) ℂ := pad_unitary (uni x)
  obtain ⟨pr,r⟩ := pad_projection proj rank dp
  obtain ⟨ρ,s,h,m,t,c⟩ := core V A au (pair E 1) (padState σ) pr (pad_state st)
    (pad_support supp) r a big b (fun x hx => (pad_leak st E (U x)).trans (leak x hx))
    (fun x hx ne => pad_coeff st (uni x) p small (move x hx ne))
  refine ⟨ι ⊕ Unit,inferInstance,inferInstance,A,ρ,au,s,h,m,t,?_⟩
  exact fun x hx ne => conclude s (au x) big gap (c x hx ne)

end BabaiDiameter.LogLog.Quantum
