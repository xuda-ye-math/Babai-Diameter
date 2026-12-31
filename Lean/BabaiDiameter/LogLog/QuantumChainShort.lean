import BabaiDiameter.LogLog.QuantumChainTree

/-! The reversed word has entropy at most the logarithm of the
dimension of matrix space, and pays a fixed entropy cost for each drop. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

theorem short_chain {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
    (V : BallSystem G) {r R γ ε : ℝ} (M : G → Matrix I I ℂ)
    (hr : 0 ≤ r) (h : LocalModel (V.sets R) ε M) (gap : Gap (V.sets R) γ M)
    (lo : 0 < γ) (hi : γ ≤ 1) (small : 100*ε ≤ γ) (n : ℕ)
    (room : (2+4*(n:ℝ))*r ≤ R) (d : Drops (V.sets r:Set G) n) :
    (n:ℝ)*γ^2 ≤ 10000*Real.log (Fintype.card I) := by
  obtain ⟨a,b,bounded,fail,pass⟩ := d
  have data : Chain.Data V M R ε γ := ⟨h,gap,⟨lo,hi⟩,small⟩
  obtain ⟨μ,_,test⟩ := data.tree hr n a b bounded fail pass 0 le_rfl
    (by linarith only [hr,room])
  obtain ⟨s,budget⟩ := test 1 (V.one le_rfl)
  have top := s.entropy_le
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at top
  linarith only [budget,top]

end BabaiDiameter.LogLog.Quantum
