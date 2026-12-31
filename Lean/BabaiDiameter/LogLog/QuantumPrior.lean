import BabaiDiameter.LogLog.QuantumWordErrors

/-! Prefix laws. The error in commuting a later state vector past the
current product grows by at most two model errors per earlier letter. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
  {V : BallSystem G} {M : G → Matrix ι ι ℂ} {P C : ℝ}

structure Prior (ps : List (Position V M P C)) (ν : Law (Matrix ι ι ℂ)) (m : ℕ) : Prop where
  unit : ∀ U ∈ ν.support, U ∈ unitaryGroup ι ℂ
  comm : ∀ p ∈ ps, ∀ U ∈ ν.support, ∀ g ∈ p.τ.support,
    (M g * U - U * M g).opNorm ≤ 2*(m:ℝ)*(1/P^10)

namespace Prior

theorem start (ps : List (Position V M P C)) : Prior ps (Law.pure 1) 0 := by
  constructor
  · intro U h
    rw [Law.support_pure,Finset.mem_singleton] at h
    rw [h]
    exact (unitaryGroup _ ℂ).one_mem
  · intro p _ U h g _
    rw [Law.support_pure,Finset.mem_singleton] at h
    rw [h,Matrix.one_mul,Matrix.mul_one,sub_self,opNorm_zero,Nat.cast_zero,mul_zero,zero_mul]

variable {ps : List (Position V M P C)} {p : Position V M P C}
  {ν : Law (Matrix ι ι ℂ)} {m : ℕ} (r : Prior (p::ps) ν m) (d : LabelData V M P C)
include r d

theorem step (before : ∀ q ∈ ps, p.Before q) :
    Prior ps (push (M ∘ p.x) p.uniform ν) (m+1) := by
  refine ⟨push_unitary _ (d.x_unit p) r.unit,?_⟩
  intro q hq U hU g hg
  obtain ⟨a,_,b⟩ := Law.mem_support_bind.mp hU
  obtain ⟨T,hT,rfl⟩ := Law.mem_support_map.mp b
  have sub := (before q hq).2.2 a
  have e : g * p.x a = p.x a * g :=
    Subgroup.mem_centralizer_iff.mp sub _ (q.supp g hg).1
  have x := d.comm_error (p.hx a).2 (q.supp g hg).2 e
  have t := r.comm q (List.mem_cons_of_mem _ hq) T hT g hg
  apply (commutator_mul (d.x_unit p a) (r.unit T hT) x t).trans_eq
  rw [Nat.cast_succ]
  ring

theorem close (hm : (m:ℝ) ≤ P) :
    ∀ U ∈ ν.support, ∀ W ∈ (p.τ.map M).support, 2 * (U*W-W*U).opNorm ≤ 1/P^6 := by
  intro U hU W hW
  obtain ⟨g,hg,rfl⟩ := Law.mem_support_map.mp hW
  rw [opNorm_sub_comm]
  exact (mul_le_mul_of_nonneg_left (r.comm p (by simp) U hU g hg) (by norm_num)).trans
    (d.tiny_prefix hm)

end Prior
end BabaiDiameter.LogLog.Quantum
