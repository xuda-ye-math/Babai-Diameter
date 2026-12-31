import BabaiDiameter.LogLog.QuantumQuotientBounds
import BabaiDiameter.LogLog.QuantumQuotientWord
import BabaiDiameter.LogLog.Chains

/-! The local model of a reduced quotient carries a transfer statement
for every sufficiently flat state and every short word of lifts. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

open scoped Classical

variable {s : Scales} {f : Frame s} {I : Type} [Fintype I] [DecidableEq I]
  {M : s.a.G → Matrix I I ℂ}

structure QuotientModel (f : Frame s) (M : s.a.G → Matrix I I ℂ) where
  τ : Law s.a.G
  supp : ∀ g ∈ τ.support, g ∈ f.D ∧ g ∈ s.original.sets ((s.P:ℝ)^600000)
  near : ∀ g ∈ f.H, g ∈ s.original.sets ((s.P:ℝ)^112) →
    (sharp (M g) * choi (τ.map M) * (sharp (M g))ᴴ - choi (τ.map M)).traceNorm ≤ 1/(s.P:ℝ)^50
  J : Type
  [ft : Fintype J]
  [dec : DecidableEq J]
  [ne : Nonempty J]
  N : f.Q → Matrix J J ℂ
  lower : (Fintype.card I)^6 ≤ 2*Fintype.card J
  upper : Fintype.card J ≤ (Fintype.card I)^6
  localModel : LocalModel (f.V.sets ((s.P:ℝ)^100000)) (1/(s.P:ℝ)^20000) N
  gap : Gap (f.V.sets ((s.P:ℝ)^100000)) (1/10^244) N
  transfer : ∀ C : ℝ, 0 ≤ C → ∀ ω : Matrix J J ℂ, State ω →
    ω ≤ (C/(Fintype.card J:ℝ)) • 1 →
    ∃ σ, State σ ∧ σ ≤ (2*C) • choi (τ.map M) ∧
      ∀ w : List f.H, (w.length:ℝ) ≤ (s.P:ℝ)^1000 →
        (∀ x ∈ w, x.val ∈ s.original.sets ((s.P:ℝ)^1000)) →
        ‖(σ * (w.map fun x => sharp (M x.val)).prod).trace -
          (ω * N (f.view.q w.prod)).trace‖ ≤ 2*w.length/(s.P:ℝ)^20000

attribute [instance] QuotientModel.ft QuotientModel.dec QuotientModel.ne

structure QuotientData (f : Frame s) (M : s.a.G → Matrix I I ℂ) where
  base : EnsembleData s.original M (s.P:ℝ)
  lo : 10^400 ≤ (Fintype.card I:ℝ)
  dim : (Fintype.card I:ℝ)^10 ≤ s.P
  τ : Law s.a.G
  supp : ∀ g ∈ τ.support, g ∈ f.D ∧ g ∈ s.original.sets ((s.P:ℝ)^600000)
  state : State (choi (τ.map M))
  estimates : ∀ a : f.H, a ∈ (s.original.restrict f.H).sets (3*(s.P:ℝ)^100000) →
    let L := sharp (M a.val)
    let ρ := choi (τ.map M)
    (L*ρ*Lᴴ-ρ).traceNorm ≤ 1/(s.P:ℝ)^300000 ∧
      (f.view.q a = 1 → (ρ*(L-1)ᴴ*(L-1)).trace.re ≤ 1/(s.P:ℝ)^1000000) ∧
      (f.view.q a ≠ 1 → ‖(ρ*L).trace‖ ≤ 1-1/10^243)

namespace QuotientData

theorem exists_data {s : Scales} (f : Frame s)
    (ctl : Layers.Controlled s.original ((s.P:ℝ)^7) f.D) (large : 10^400 ≤ s.q)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (M : s.a.G → Matrix I I ℂ)
    (lo : s.W^10 ≤ (Fintype.card I:ℝ)) (hi : (Fintype.card I:ℝ) ≤ (s.a.Y:ℝ)^2)
    (model : LocalModel (s.original.sets ((s.P:ℝ)^(10^7:ℕ))) (1/(s.P:ℝ)^(10^7:ℕ)) M)
    (gap : Gap (s.original.sets ((s.P:ℝ)^(10^7:ℕ))) (1/10^242) M) :
    Nonempty (QuotientData f M) := by
  have w : 10^400 ≤ s.W := large.trans (s.q_le.trans s.ℓ_le)
  have p := w.trans s.W_le_P
  have dl := w.trans ((le_self_pow₀ s.W1 (by decide : (10:ℕ) ≠ 0)).trans lo)
  have dim : (Fintype.card I:ℝ)^10 ≤ s.P := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 10).trans
    rw [← pow_mul]
    exact s.Y_power (by norm_num; linarith only [s.ℓ_large])
  have size := s.a.card_le.trans s.X_bound
  have normal : f.H ≤ Subgroup.normalizer (f.D:Set s.a.G) :=
    Subgroup.le_normalizer.trans (residual_normalizer _ _)
  obtain ⟨τ,supp,state,est⟩ := ensemble s.original M _ p model dim size gap f.H f.D
    (residual_le _ _) normal ctl
  refine ⟨⟨EnsembleData.of_model p model dim size gap,dl,dim,τ,supp,state,?_⟩⟩
  intro a ha
  obtain ⟨near,small,bound⟩ := est a.val a.property (s.original.mem_restrict.mp ha)
  exact ⟨near,fun h => small (f.reduced.kill.mp h),
    fun h => bound (mt f.reduced.kill.mpr h)⟩

variable (d : QuotientData f M)

theorem near (g : s.a.G) (hg : g ∈ f.H) (hb : g ∈ s.original.sets ((s.P:ℝ)^112)) :
    (sharp (M g) * choi (d.τ.map M) * (sharp (M g))ᴴ - choi (d.τ.map M)).traceNorm ≤
      1/(s.P:ℝ)^50 := by
  have inc : (s.P:ℝ)^112 ≤ 3*(s.P:ℝ)^100000 :=
    (d.base.base.scale (by decide : (112:ℕ) ≤ 100000)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have h := d.estimates ⟨g,hg⟩ (s.original.mem_restrict.mpr (s.original.mono inc hb))
  have p := s.Pp
  exact h.1.trans (one_div_le_one_div_of_le (by positivity) (d.base.base.scale (by decide)))

end QuotientData
end BabaiDiameter.LogLog.Quantum
