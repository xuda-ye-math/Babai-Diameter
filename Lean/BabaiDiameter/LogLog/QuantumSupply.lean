import BabaiDiameter.LogLog.QuantumSupplyTransfer

/-! Supply a position in the original model by testing the short
conjugated differences in the quotient. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

open scoped Classical

theorem supply {s : Scales} (large : 10^600 ≤ s.q)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (M : s.a.G → Matrix I I ℂ)
    (model : LocalModel (s.original.sets ((s.P:ℝ)^(10^7:ℕ))) (1/(s.P:ℝ)^(10^7:ℕ)) M)
    (f : Frame s) (d : QuotientModel f M) (V : BallSystem f.Q)
    (short : V.sets 2 ⊆ f.V.sets ((s.P:ℝ)^100)) {k : ℕ}
    (lo : 2 ≤ k) (hi : (k:ℝ) ≤ s.P) (x : Fin k → f.Q) (inj : Function.Injective x)
    (sm : ∀ i, x i ∈ V.sets (1/10))
    (pool : ∀ z ∈ V.sets 2, z ≠ 1 →
      (k:ℝ)^3 * (((V.sets 2).filter (fun g => Commute g z)).card:ℝ) < (V.sets (1/10)).card)
    {C : ℝ} (one : 1 ≤ C) (size : 100*(2*C) ≤ Real.sqrt k)
    (ω : Matrix d.J d.J ℂ) (state : State ω)
    (dom : ω ≤ (C/(Fintype.card d.J:ℝ)) • 1)
    (coef : ∀ z ∈ V.sets 2, z ≠ 1 → ‖(ω*d.N z).trace‖ ≤ 1/(2*k:ℝ)) :
    ∃ p : Position s.original M s.P (2*C),
      p.H = f.H ∧ p.D = f.D ∧ p.k = k ∧
        ∀ a, ∃ (b : f.H) (i : Fin k), b.val = p.x a ∧ f.view.q b = x i := by
  obtain ⟨l,proj⟩ := Supply.labels short (x:=x) ⟨inj,sm,pool⟩
  obtain ⟨σ,hs,le,coeff⟩ :=
    Supply.coefficients d l model (Supply.hundred s large) lo hi one ω state dom coef
  let p : Position s.original M s.P (2*C) := {
    H := f.H
    D := f.D
    le := residual_le _ _
    normal := Subgroup.le_normalizer.trans (residual_normalizer _ _)
    k := k
    k2 := by exact_mod_cast lo
    kp := hi
    large := size
    x := fun a => (l.x a).val
    y := fun e => (l.y e).val
    hx := fun a => ⟨(l.x a).property,l.hx a⟩
    hy := fun e => ⟨(l.y e).property,l.hy e⟩
    τ := d.τ
    supp := d.supp
    near := d.near
    σ := σ
    E := 0
    state := hs
    pos := le_rfl
    small := by simp
    dom := by rw [add_zero]; exact le
    coeff := coeff
  }
  exact ⟨p,rfl,rfl,rfl,fun a => ⟨l.x a,a,rfl,proj a⟩⟩

end BabaiDiameter.LogLog.Quantum
