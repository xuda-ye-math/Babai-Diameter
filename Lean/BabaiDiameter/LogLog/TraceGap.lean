import BabaiDiameter.LogLog.Enlarge

/-! Uniform trace deficit from a separated model and local
commutator tests. The enlargement is independent of the group. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Matrix Real Finset
open scoped ComplexOrder Kronecker
variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {Ω : Finset G} {M : G → Matrix I I ℂ} {ε δ γ : ℝ}

set_option maxRecDepth 15000 in
theorem trace_gap {V : BallSystem G} {s r : ℝ} {X : ℕ}
    (modl : LocalModel Ω ε M) (sep : Separated Ω (1/20000) M)
    (large : 10^40 ≤ X) (dim : (Fintype.card I:ℝ) ≤ (X:ℝ)^3)
    (prec : ε ≤ 1/(X:ℝ)^1000)
    (sp : 0 ≤ s) (le : s*(X:ℝ)^1500 ≤ r) (dom : V.sets ((X:ℝ)^20000*r) ⊆ Ω)
    (vol : log ((V.sets (s*(X:ℝ)^1500)).card:ℝ) ≤ X)
    (sim : Trace.LocalTests V Trace.tests r Ω) {w : G} (hw : w ∈ V.sets s) (nw : w ≠ 1) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (N : G → Matrix J J ℂ),
      Fintype.card I ≤ Fintype.card J ∧ Fintype.card J ≤ 3*Fintype.card I ∧
      LocalModel (V.sets s) (1/(X:ℝ)^970) N ∧ Separated (V.sets s) (1/20000) N ∧
      Gap (V.sets s) (1/10^242) N ∧
      ∀ δ, Lifted (V.sets s) δ M → Lifted (V.sets s) (δ + 1/(X:ℝ)^970) N := by
  have big : (10:ℝ)^40 ≤ X := by exact_mod_cast large
  have xp : 1 ≤ (X:ℝ) := by linarith
  have a := (le_mul_of_one_le_right sp (one_le_pow₀ xp)).trans le
  have b := (V.mono (a.trans (le_mul_of_one_le_left (sp.trans a)
    (one_le_pow₀ (n:=20000) xp)))).trans dom
  exact Trace.enlarge (modl.restrict b (V.one sp) (fun _ h => V.inv h) le_rfl)
    (fun x h => sep x (b h)) big prec (Trace.success modl sep large dim prec sp le dom vol sim hw nw)
    hw nw

end BabaiDiameter.LogLog
