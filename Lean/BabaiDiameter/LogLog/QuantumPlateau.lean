import BabaiDiameter.LogLog.QuantumPlateauClimb

/-! A common state from an entropy plateau for short conjugations. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

theorem plateau {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (V : BallSystem G) (U : G →* Matrix ι ι ℂ)
    (uni : ∀ x, U x ∈ unitaryGroup ι ℂ) (E σ : Matrix ι ι ℂ)
    (proj : Eᴴ = E) (idem : E*E = E) (st : State σ) (supp : E*σ = σ)
    {d L a ε δ : ℝ} (rank : (E.rank:ℝ) ≤ d) (dp : 1 ≤ d) (lp : 1 ≤ L)
    (density : d*σ.opNorm ≤ L) (ap : 0 < a) {J : ℕ} (jp : 1 ≤ J)
    (ep : 0 < ε) (es : ε ≤ 1/32)
    (leak : ∀ x ∈ V.sets ((J:ℝ)*a), ((1-E)*U x*CFC.sqrt σ).frobeniusNorm ≤ ε)
    (small : ∀ x ∈ V.sets ((2*J+1)*a), x ≠ 1 → ‖trace (σ*U x)‖ ≤ δ) :
    ∃ ρ : Matrix ι ι ℂ, State ρ ∧ E*ρ = ρ ∧ d*ρ.opNorm ≤ 2*L ∧
      (∀ x ∈ V.sets a, x ≠ 1 → ‖trace (ρ*U x)‖ ≤ δ+4*ε) ∧
      ∀ x ∈ V.sets a, (CFC.sqrt ρ*U x-U x*CFC.sqrt ρ).frobeniusNorm^2 ≤
        1000*(log L/J+ε*log (2*L/ε)) := by
  have h : IsStarProjection E := ⟨idem,proj⟩
  obtain ⟨F,f,start⟩ := Plateau.start uni h st supp dp density ap leak small
  have j : 0 < (J:ℝ) := Nat.cast_pos.mpr jp
  have high : log d < entropy (F 1) + J*(log L/J + ε*log (2*L/ε)) := by
    have p := mul_pos j (mul_pos ep (zero_lt_one.trans_le (Plateau.scale lp ep es)))
    rw [start,mul_add,mul_div_cancel₀ _ j.ne']
    linarith only [p,Plateau.lower st dp lp density]
  obtain ⟨ρ,v,k⟩ := Plateau.seek uni h rank dp lp ap ep es
    (le_add_of_nonneg_left (div_nonneg (log_nonneg lp) j.le)) f high
  exact ⟨ρ,v.state,v.supp,v.cap,v.coeff,k⟩

end BabaiDiameter.LogLog.Quantum
