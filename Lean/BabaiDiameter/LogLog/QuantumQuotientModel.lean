import BabaiDiameter.LogLog.QuantumQuotientTransfer

/-! Build the quotient model from the ensemble and the rounded
amplification. The test state is chosen before the word of lifts. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

open scoped Classical

private theorem round_budget {G Q K J : Type} [Group G] [Group Q] [Fintype K] [DecidableEq K]
  [Fintype J] [DecidableEq J] {V : BallSystem G} {q : G →* Q} {Ω : Finset Q}
  {L : G → Matrix K K ℂ} {W : Matrix K J ℂ} {r ε : ℝ}
    {δ η : ℝ} [Nonempty J] (d : QuotientCorner V q Ω L W r ε)
    (budget : 10*ε < 1 ∧ 4*(10*ε) ≤ δ ∧ 13*ε ≤ η) :
    ∃ N : Q → Matrix J J ℂ, LocalModel Ω δ N ∧
      ∀ a ∈ V.sets r, (L a * W - W * N (q a)).opNorm ≤ 13*ε := by
  obtain ⟨N,model,near⟩ := d.round budget.1
  exact ⟨N,model.restrict (Finset.Subset.refl _) model.one model.inv budget.2.1,near⟩

namespace QuotientData

variable {s : Scales} {f : Frame s} {I : Type} [Fintype I] [DecidableEq I]
  {M : s.a.G → Matrix I I ℂ}
  [Nonempty I] (d : QuotientData f M)

theorem Rounded.model {J : Type} [Fintype J] [DecidableEq J] (e : Rounded d J) :
    Nonempty (QuotientModel f M) := by
  let := e.nonempty
  obtain ⟨N,hN,near⟩ := round_budget e.corner (QuotientBounds.errors d.base.large)
  exact ⟨⟨d.τ,d.supp,d.near,J,N,e.lower,e.upper,hN,e.gap near,e.transfer near hN⟩⟩

include d in
theorem descend : Nonempty (QuotientModel f M) := by
  obtain ⟨E,proj,marg,rank,bound,comm⟩ :=
    rounding _ d.state ((Fintype.card I)^6) (by positivity)
  obtain ⟨W,iso,span⟩ := proj.exists_isometry
  let e : Rounded d (Fin E.rank) :=
    ⟨E,proj,marg,rank,bound,comm,Fintype.card_fin _,W,iso,span⟩
  exact e.model d

end QuotientData

theorem quotient_model {s : Scales} (f : Frame s)
    (ctl : Layers.Controlled s.original ((s.P:ℝ)^7) f.D) (large : 10^400 ≤ s.q)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (M : s.a.G → Matrix I I ℂ)
    (lo : s.W^10 ≤ (Fintype.card I:ℝ)) (hi : (Fintype.card I:ℝ) ≤ (s.a.Y:ℝ)^2)
    (model : LocalModel (s.original.sets ((s.P:ℝ)^(10^7:ℕ))) (1/(s.P:ℝ)^(10^7:ℕ)) M)
    (gap : Gap (s.original.sets ((s.P:ℝ)^(10^7:ℕ))) (1/10^242) M) :
    Nonempty (QuotientModel f M) := by
  obtain ⟨d⟩ := QuotientData.exists_data f ctl large M lo hi model gap
  exact d.descend

end BabaiDiameter.LogLog.Quantum
