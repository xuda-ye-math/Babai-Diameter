import BabaiDiameter.LogLog.QuantumChainTest

/-! On undoing the prefix, the sign of the next bit is detected by
whether the remaining group element commutes with the current witness. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Chain

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {M : G → Matrix I I ℂ} {r t k R ε γ : ℝ}

structure Data (V : BallSystem G) (M : G → Matrix I I ℂ) (R ε γ : ℝ) : Prop where
  model : LocalModel (V.sets R) ε M
  gap : Gap (V.sets R) γ M
  range : γ ∈ Set.Ioc 0 1
  small : 100*ε ≤ γ

namespace Data

variable (d : Data V M R ε γ) (hk : 0 ≤ k) (room : 4*k ≤ R) {x u p : G}
  (hx : x ∈ V.sets k) (hu : u ∈ V.sets k) (hp : p ∈ V.sets k)

include d hk room in
theorem unit {x : G} (hx : x ∈ V.sets k) : M x ∈ unitaryGroup I ℂ :=
  d.model.unitary _ (V.mono (by linarith only [hk,room]) hx)

include d hk room hx hu in
theorem commutator :
    u⁻¹*x*u*x⁻¹ ∈ V.sets R ∧
      (M (u⁻¹*x*u*x⁻¹) - (M u)ᴴ * (M x * M u * (M x)ᴴ)).opNorm ≤ 3*ε := by
  have sub : V.sets k ⊆ V.sets R := V.mono (by linarith only [hk,room])
  have letters : ∀ a ∈ [u⁻¹,x,u,x⁻¹], a ∈ V.sets k := by
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨V.inv hu,hx,hu,V.inv hx⟩
  have dom : V.sets ((([u⁻¹,x,u,x⁻¹].length):ℝ)*k) ⊆ V.sets R := by
    apply V.mono
    norm_num
    exact room
  constructor
  · simpa only [List.prod_cons,List.prod_nil,mul_one,mul_assoc] using dom (V.product hk _ letters)
  · have h := d.model.ball_error V hk _ letters dom
    rw [show ([u⁻¹,x,u,x⁻¹].length-1:ℕ) = 3 from rfl] at h
    simpa only [List.prod_cons,List.prod_nil,List.map_cons,List.map_nil,mul_one,Matrix.mul_one,
      Nat.cast_ofNat,d.model.adjoint x (sub hx),d.model.adjoint u (sub hu),mul_assoc,Matrix.mul_assoc]
      using h

variable [Nonempty I]
include d hk room hx hu hp

theorem undo_error :
    |(pure (M (u*p)) * probe (M p) (M x)).trace.re -
      (pure (M u) * sharp (M x)).trace.re| ≤ 2*ε := by
  have up := V.mono (by linarith only [hk,room] : k+k ≤ R) (V.mul hk hk hu hp)
  have sub : V.sets k ⊆ V.sets R := V.mono (by linarith only [hk,room])
  exact probe_error (d.unit hk room hp) (d.unit hk room hx) (d.model.unitary _ up)
    (d.unit hk room hu) (d.model.approx _ (sub hu) _ (sub hp) up)

theorem high (comm : Commute x u) :
    1-5*ε ≤ (pure (M (u*p)) * probe (M p) (M x)).trace.re := by
  have eq : u⁻¹*x*u*x⁻¹ = 1 := by
    rw [mul_assoc u⁻¹ x,comm.eq,inv_mul_cancel_left,mul_inv_cancel]
  have a := (d.commutator hk room hx hu).2
  rw [eq,d.model.identity] at a
  linarith only [trivial_coeff a,(abs_le.mp (d.undo_error hk room hx hu hp)).1]

theorem low (noncomm : ¬ Commute x u) :
    (pure (M (u*p)) * probe (M p) (M x)).trace.re ≤ 1-γ+5*ε := by
  have ne : u⁻¹*x*u*x⁻¹ ≠ 1 := by
    intro h
    apply noncomm
    change x*u = u*x
    calc
      _ = u * (u⁻¹*x*u*x⁻¹) * x := by group
      _ = _ := by rw [h,mul_one]
  obtain ⟨dom,err⟩ := d.commutator hk room hx hu
  have a := (Complex.re_le_norm _).trans (pure_gap err (d.gap _ dom ne))
  linarith only [a,(abs_le.mp (d.undo_error hk room hx hu hp)).2]

end Data
end Chain
end BabaiDiameter.LogLog.Quantum
