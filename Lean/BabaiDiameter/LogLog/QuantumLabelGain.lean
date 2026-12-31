import BabaiDiameter.LogLog.QuantumSuffixAction

/-! The weighted trace estimate forces a definite entropy increment.
The prefix and suffix then pay for that increment. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

private theorem obstruction {C k u v m : ℝ} (hc : 1 ≤ C)
    (tiny : C * (u+v) ≤ 1/100) (ku : k * u ≤ 1/100)
    (large : 100*C ≤ Real.sqrt k) (small : m ≤ 1/100) :
    ¬ 1 - 2*C*(1/(10*C)) - C*(u+v) - m ≤
      Real.sqrt (3*C / Real.sqrt k + 3*m) + 3*k*u := by
  have p : 0 < C := by linarith
  have q : 0 < Real.sqrt k := by linarith
  have t : 3*C / Real.sqrt k ≤ 3/100 := (div_le_iff₀ q).mpr (by linarith)
  have r : Real.sqrt (3*C / Real.sqrt k + 3*m) ≤ 1/4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have e : 2*C*(1/(10*C)) = 1/5 := by field_simp; ring
  linarith only [tiny,ku,small,r,e]

private theorem gain_arithmetic {k d C δ p s E S : ℝ} (hc : 1 ≤ C)
    (lower : 1 / (10*C) * log k < S - log d)
    (pref : E - log d ≤ p + 2*d^3*δ*log (exp 1 / δ))
    (suf : S - E ≤ s + 2*k*d*δ*log (exp 1 / δ))
    (tiny : 2*(d^3+k*d)*δ*log (exp 1/δ) ≤ log k / (20*C)) :
    log k / (20*C) ≤ p+s := by
  have c : 0 < C := by linarith
  have t : 1 / (10*C) * log k = 2 * (log k / (20*C)) := by field_simp; ring
  rw [t] at lower
  linarith only [lower,pref,suf,tiny]

variable {ι κ Z : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype Z]
  {X Y : κ → Matrix ι ι ℂ} {A : Z → Matrix ι ι ℂ}
  {τ ν ξ : Law (Matrix ι ι ℂ)}
  {σ E : Matrix (ι × ι) (ι × ι) ℂ} {u v δ C : ℝ}
  (μ : Law κ) (ζ : Law Z)
  (ux : ∀ a, X a ∈ unitaryGroup ι ℂ) (uy : ∀ a, Y a ∈ unitaryGroup ι ℂ)
  (ua : ∀ z, A z ∈ unitaryGroup ι ℂ)
  (supp : ∀ U ∈ τ.support, U ∈ unitaryGroup ι ℂ)
  (hc : 1 ≤ C) (hs : State σ) (pe : 0 ≤ E) (dom : σ ≤ C • choi τ + E)
  (coeff : ∀ a b e f, a ≠ b → e ≠ f →
    ‖(σ * (W X Y e b a)ᴴ * W X Y f b a).trace‖ ≤ 1 / (Fintype.card κ:ℝ))
  (near : ∀ e, (sharp (Y e) * choi τ * (sharp (Y e))ᴴ - choi τ).traceNorm ≤ v)
  (hu : 0 ≤ u) (hv : 0 ≤ v)
  (comm : ∀ Q : Matrix (κ × ι) (κ × ι) ℂ, 0 ≤ Q → Q ≤ 1 →
    (∀ a, (twirl ζ A Q * hat (X a) - hat (X a) * twirl ζ A Q).opNorm ≤ u) ∧
    (∀ a, (twirl ζ A Q * hat (Y a) - hat (Y a) * twirl ζ A Q).opNorm ≤ u))
  (k2 : 2 ≤ (Fintype.card κ:ℝ)) (tiny : C*(u+v) ≤ 1/100)
  (ku : (Fintype.card κ:ℝ)*u ≤ 1/100) (large : 100*C ≤ Real.sqrt (Fintype.card κ))
  (small : E.trace.re ≤ 1/100)

include ux uy ua supp hc hs pe dom coeff near hu hv comm k2 tiny ku large small

theorem label_entropy_gap :
    1 / (10*C) * log (Fintype.card κ) <
      entropy (twirl ζ (fun z => (A z)ᴴ) (omegaState X (choi τ))) - log (Fintype.card ι) := by
  have c : 0 < C := by linarith
  have hη : 0 ≤ 1/(10*C) := by positivity
  apply lt_of_not_ge
  intro b
  obtain ⟨Q,p,q,t,m⟩ := twirl_cut ζ ua k2 (omega_state ux supp) (omega_le ux supp) hη b
  obtain ⟨cx,cy⟩ := comm Q p q
  obtain ⟨p',q'⟩ := twirl_effect ζ ua p q
  exact obstruction hc tiny ku large small
    (weighted ux uy supp k2 hu hv hη hc hs pe dom coeff p' q' t m cx cy near)

theorem label_gain [DecidableEq Z] (unif : ∀ a, μ.mass a = (Fintype.card κ:ℝ)⁻¹)
    (suppν : ∀ U ∈ ν.support, U ∈ unitaryGroup ι ℂ)
    (suppξ : ∀ U ∈ ξ.support, U ∈ unitaryGroup ι ℂ) (d : 0 < δ ∧ δ ≤ 1)
    (pref : ∀ U ∈ ν.support, ∀ V ∈ τ.support, 2 * (U * V - V * U).opNorm ≤ δ)
    (suf : ∀ U ∈ ξ.support, (hat U * omegaState X (choi τ) * (hat U)ᴴ -
      omegaState X (choi τ)).traceNorm ≤ δ)
    (err : 2 * ((Fintype.card ι:ℝ)^3 + (Fintype.card κ:ℝ) * Fintype.card ι) *
      δ * log (exp 1 / δ) ≤ log (Fintype.card κ) / (20*C)) :
    log (Fintype.card κ) / (20*C) ≤
      entropy (choi (push X μ ν)) - entropy (choi ν) +
      (entropy (choi (push (fun z => (A z)ᴴ) ζ ξ)) - entropy (choi ξ)) := by
  have lower := label_entropy_gap ζ ux uy ua supp hc hs pe dom coeff near hu hv comm k2
    tiny ku large small
  have p := («prefix» μ unif ux supp suppν pref d).2
  have marg (i j : ι) : ∑ a, omegaState X (choi τ) (a,i) (a,j) =
      ((Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ)) i j :=
    congrArg (fun M => M i j) (omega_right ux supp)
  have adj (z : Z) : (A z)ᴴ ∈ unitaryGroup ι ℂ := Unitary.star_mem (ua z)
  have s := (suffix ζ adj suppξ (omega_state ux supp) marg suf d).2
  exact gain_arithmetic hc lower p s err

end BabaiDiameter.LogLog.Quantum
