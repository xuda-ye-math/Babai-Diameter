import BabaiDiameter.LogLog.QuantumPositionLaw

/-! Model errors from two commuting factors and from the two conjugating
words. The latter act identically on the subgroup, not necessarily on G. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker
open scoped commutatorElement

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
  {V : BallSystem G} {M : G → Matrix ι ι ℂ} {P C : ℝ}

namespace LabelData
variable (d : LabelData V M P C)
include d

theorem comm_error {x g : G} (hx : x ∈ V.sets (P^100))
    (hg : g ∈ V.sets (P^600000)) (e : g*x = x*g) :
    (M g * M x - M x * M g).opNorm ≤ 2 * (1/P^10) := by
  have a := d.balls (by decide : (100:ℕ) ≤ 600000) hx
  apply (opNorm_sub_le_add_sub _ (M (g*x)) _).trans
  rw [two_mul,opNorm_sub_comm (M g * M x)]
  exact add_le_add (d.pair_error hg a) (by rw [e]; exact d.pair_error a hg)

theorem five_error {g x u : G} (hg : g ∈ V.sets (P^600000)) (hx : x ∈ V.sets (P^600000))
    (hu : u ∈ V.sets (P^600000)) :
    (M (g*x*u*x⁻¹*g⁻¹) - M g * (M x * M u * (M x)ᴴ) * (M g)ᴴ).opNorm ≤ 4*(1/P^10) := by
  have t := d.model.ball_error V (pow_nonneg d.pos.le 600000) [g,x,u,x⁻¹,g⁻¹]
    (by simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
      and_true]; exact ⟨hg,hx,hu,V.inv hx,V.inv hg⟩)
    (d.domain (by simp only [List.length_cons,List.length_nil]; norm_num; linarith [d.large]))
  have bx := d.balls (by decide : (600000:ℕ) ≤ 600001) hx
  have bg := d.balls (by decide : (600000:ℕ) ≤ 600001) hg
  rw [show ([g,x,u,x⁻¹,g⁻¹].length-1:ℕ) = 4 from rfl] at t
  simpa only [List.prod_cons,List.prod_nil,List.map_cons,List.map_nil,mul_one,Matrix.mul_one,
    Nat.cast_ofNat,d.model.adjoint _ bx,d.model.adjoint _ bg,
    mul_assoc,Matrix.mul_assoc] using t

theorem action_error (p : Position V M P C) {g : G} (hg : g ∈ p.H)
    (bg : g ∈ V.sets (P^112))
    (central : ∀ a, ⁅p.x a,g⁆ ∈ Subgroup.centralizer (p.D : Set G)) :
    ∀ a, ∀ U ∈ (p.τ.map M).support,
      (M g * ((M ∘ p.x) a * U * ((M ∘ p.x) a)ᴴ) * (M g)ᴴ -
        (M ∘ p.x) a * (M g * U * (M g)ᴴ) * ((M ∘ p.x) a)ᴴ).opNorm ≤ 8*(1/P^10) := by
  intro a U hU
  obtain ⟨u,s,rfl⟩ := Law.mem_support_map.mp hU
  have uD := (p.supp u s).1
  have bu := (p.supp u s).2
  have bx := d.balls (by decide : (100:ℕ) ≤ 600000) (p.hx a).2
  have bh := d.balls (by decide : (112:ℕ) ≤ 600000) bg
  have first := d.five_error bh bx bu
  have second := d.five_error bx bh bu
  rw [p.same_action hg uD a (central a),opNorm_sub_comm] at first
  exact (opNorm_sub_le_add_sub _ _ _).trans ((add_le_add first second).trans_eq (by ring))

theorem position_action [Nonempty ι] (p : Position V M P C) {g : G} (hg : g ∈ p.H)
    (bg : g ∈ V.sets (P^112))
    (central : ∀ a, ⁅p.x a,g⁆ ∈ Subgroup.centralizer (p.D : Set G))
    {Z : Matrix ι ι ℂ} (hz : Z ∈ unitaryGroup ι ℂ)
    {m : ℝ} (hm : m ≤ P) (close : ((M g)ᴴ - Z).opNorm ≤ m * (1/P^10)) :
    (hat Z * omegaState (M ∘ p.x) (choi (p.τ.map M)) * (hat Z)ᴴ -
      omegaState (M ∘ p.x) (choi (p.τ.map M))).traceNorm ≤ 1/P^6 := by
  let := p.nonempty
  have dist : (M g - Zᴴ).opNorm ≤ m * (1/P^10) := by
    rwa [← opNorm_conjTranspose,conjTranspose_sub,conjTranspose_conjTranspose]
  have bound := suffix_action_replace (d.x_unit p) (d.state_support p) (d.unit (by decide) bg)
    (d.action_error p hg bg central) (p.near _ hg bg)
    (show Zᴴ ∈ unitaryGroup ι ℂ from Unitary.star_mem hz) dist
  rw [hat_adjoint,conjTranspose_conjTranspose] at bound
  exact bound.trans (d.tiny_suffix hm)

end LabelData
end BabaiDiameter.LogLog.Quantum
