import BabaiDiameter.LogLog.QuantumLabelErrors

/-! A single law for each subgroup, independent of the test that will
be averaged. Unitary extension outside the model ball is immaterial on
the support of every law and its short translates. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
  {V : BallSystem G} {M : G → Matrix ι ι ℂ} {P C : ℝ}

def extendModel (V : BallSystem G) (M : G → Matrix ι ι ℂ) (P : ℝ)
    (g : G) : Matrix ι ι ℂ := by
  classical
  exact if g ∈ V.sets (P^600001) then M g else 1

omit [Fintype ι] in
theorem extend_eq {g : G} (hg : g ∈ V.sets (P^600001)) :
    extendModel V M P g = M g := by
  classical
  rw [extendModel,ite_eq_left hg]

structure ShiftLaw (V : BallSystem G) (H : Subgroup G) (P : ℝ) where
  law : Law G
  supp : ∀ g ∈ law.support, g ∈ H ∧ g ∈ V.sets (P^110)
  shift : ∀ x ∈ H, x ∈ V.sets (P^100) →
    statDist (law.map (fun g => x*g)) law ≤ 1/P^7

namespace LabelData
variable (d : LabelData V M P C)
include d

theorem extended_unit (g : G) : extendModel V M P g ∈ unitaryGroup ι ℂ := by
  classical
  by_cases h : g ∈ V.sets (P^600001)
  · rw [extend_eq h]
    exact d.model.unitary _ h
  · rw [extendModel,ite_eq_right h]
    exact (unitaryGroup ι ℂ).one_mem

theorem domain {m : ℝ} (hm : m ≤ P) :
    V.sets (m*P^600000) ⊆ V.sets (P^600001) := by
  apply V.mono
  exact (mul_le_mul_of_nonneg_right hm (pow_nonneg d.pos.le 600000)).trans_eq
    (pow_succ' P 600000).symm

theorem pair_domain {x g : G} (hx : x ∈ V.sets (P^600000)) (hg : g ∈ V.sets (P^600000)) :
    x*g ∈ V.sets (P^600001) := by
  have p := d.pos
  apply d.domain (m:=2) (by linarith [d.large])
  rw [two_mul]
  exact V.mul (by positivity) (by positivity) hx hg

theorem pair_error {x g : G} (hx : x ∈ V.sets (P^600000)) (hg : g ∈ V.sets (P^600000)) :
    (M (x*g) - M x * M g).opNorm ≤ 1/P^10 :=
  d.model.approx _ (d.balls (by decide) hx) _ (d.balls (by decide) hg) (d.pair_domain hx hg)

theorem x_unit (p : Position V M P C) (a : Fin p.k) :
    (M ∘ p.x) a ∈ unitaryGroup ι ℂ :=
  d.unit (by decide) (p.hx a).2

theorem y_unit (p : Position V M P C) (a : Fin p.k) :
    (M ∘ p.y) a ∈ unitaryGroup ι ℂ :=
  d.unit (by decide) (p.hy a).2

theorem state_support (p : Position V M P C) :
    ∀ U ∈ (p.τ.map M).support, U ∈ unitaryGroup ι ℂ := by
  intro U h
  obtain ⟨g,hg,rfl⟩ := Law.mem_support_map.mp h
  exact d.unit (by decide) (p.supp g hg).2

theorem state_near (p : Position V M P C) (e : Fin p.k) :
    (sharp ((M ∘ p.y) e) * choi (p.τ.map M) * (sharp ((M ∘ p.y) e))ᴴ -
      choi (p.τ.map M)).traceNorm ≤ 1/P^50 :=
  p.near _ (p.hy e).1 (d.balls (by decide) (p.hy e).2)

variable [Fintype G]

theorem shift_exists (H : Subgroup G) : Nonempty (ShiftLaw V H P) := by
  obtain ⟨t,_,up,ne,dist⟩ := translation V H d.large d.size
  refine ⟨unifOn _ ne,?_,dist⟩
  intro g hg
  rw [support_unifOn] at hg
  obtain ⟨j,b⟩ := subgroupBall_mem.mp hg
  exact ⟨j,V.mono up b⟩

def shift (d : LabelData V M P C) (H : Subgroup G) : ShiftLaw V H P :=
  Classical.choice (d.shift_exists H)

theorem twirl_short {J : Subgroup G} {x : G} (hx : x ∈ J) (xb : x ∈ V.sets (P^100))
    {κ : Type} [Fintype κ] [DecidableEq κ] (Q : Matrix (κ × ι) (κ × ι) ℂ)
    (pos : 0 ≤ Q) (ub : Q ≤ 1) :
    (twirl (d.shift J).law (extendModel V M P) Q * hat (M x) -
      hat (M x) * twirl (d.shift J).law (extendModel V M P) Q).opNorm ≤ 1/P^5 := by
  apply le_trans _ d.tiny_twirl
  refine twirl_comm (d.unit (by decide) xb) d.extended_unit ((d.shift J).shift _ hx xb)
    ?_ pos ub
  intro g hg
  have bg := ((d.shift J).supp g hg).2
  have a := d.balls (by decide : (100:ℕ) ≤ 600000) xb
  have b := d.balls (by decide : (110:ℕ) ≤ 600000) bg
  rw [extend_eq (d.pair_domain a b),extend_eq (d.balls (by decide) bg)]
  exact d.pair_error a b

end LabelData
end BabaiDiameter.LogLog.Quantum
