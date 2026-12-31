import BabaiDiameter.LogLog.QuantumSupplyLifts

/-! The test state is fixed independently of the chosen pair of labels
and the two conjugators. No additional positive error is necessary. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker
open scoped Classical commutatorElement

namespace Supply

variable {s : Scales} {f : Frame s} {V : BallSystem f.Q} {k : ℕ}

theorem hundred (s : Scales) (large : 10^600 ≤ s.q) : 100 ≤ (s.P:ℝ) :=
  (by norm_num : (100:ℝ) ≤ 10^2).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : (2:ℕ) ≤ 600)).trans
      (large.trans (s.q_le.trans (s.ℓ_le.trans s.W_le_P))))

theorem error {P : ℝ} (hp : 100 ≤ P) (lo : 2 ≤ k) (hi : (k:ℝ) ≤ P) :
    2*((8:ℕ):ℝ)/P^20000 + 1/(2*k:ℝ) ≤ 1/(k:ℝ) := by
  have p : 0 < P := by linarith only [hp]
  have kp : 0 < (k:ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) lo
  have h : 2*((8:ℕ):ℝ)/P^20000 ≤ 1/(2*k:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply le_trans _ (pow_le_pow_right₀ (by linarith only [hp] : 1 ≤ P) (by decide : (2:ℕ) ≤ 20000))
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hp p.le,hi,p]
  apply (add_le_add_left h _).trans_eq
  field_simp
  ring

theorem coefficients {I : Type} [Fintype I] [DecidableEq I] {M : s.a.G → Matrix I I ℂ}
    (d : QuotientModel f M) (l : Labels f V k)
    (model : LocalModel (s.original.sets ((s.P:ℝ)^(10^7:ℕ))) (1/(s.P:ℝ)^(10^7:ℕ)) M)
    (hp : 100 ≤ (s.P:ℝ)) (lo : 2 ≤ k) (hi : (k:ℝ) ≤ s.P) {C : ℝ} (one : 1 ≤ C)
    (ω : Matrix d.J d.J ℂ) (state : State ω)
    (dom : ω ≤ (C/(Fintype.card d.J:ℝ)) • 1)
    (coef : ∀ z ∈ V.sets 2, z ≠ 1 → ‖(ω*d.N z).trace‖ ≤ 1/(2*k:ℝ)) :
    ∃ σ, State σ ∧ σ ≤ (2*C) • choi (d.τ.map M) ∧
      ∀ a b e j, a ≠ b → e ≠ j →
        ‖(σ * (W (M ∘ (fun i => (l.x i).val)) (M ∘ (fun i => (l.y i).val)) e b a)ᴴ *
          W (M ∘ (fun i => (l.x i).val)) (M ∘ (fun i => (l.y i).val)) j b a).trace‖ ≤ 1/(k:ℝ) := by
  obtain ⟨σ,sσ,le,test⟩ := d.transfer C (zero_le_one.trans one) ω state dom
  refine ⟨σ,sσ,le,?_⟩
  intro a b e j ab ej
  have h := test _ (l.length_le a b e j) (l.short a b e j)
  rw [l.matrix model,length,← Matrix.mul_assoc] at h
  have t := coef _ (l.inside a b e j) (l.nontrivial ab ej)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h t).trans (error hp lo hi))

end Supply
end BabaiDiameter.LogLog.Quantum
