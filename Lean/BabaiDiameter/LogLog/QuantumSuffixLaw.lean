import BabaiDiameter.LogLog.QuantumPrior

/-! Suffixes use the adjoint product, so that extending the suffix is
again a left multiplication. Each possible suffix is close to the
model value of a short word in the next subgroup. -/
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

theorem suffix_radius {m : ℝ} (hm : m ≤ P) : m * P^110 ≤ P^112 := by
  have p := d.pos
  apply (mul_le_mul_of_nonneg_right hm (pow_nonneg p.le 110)).trans
  exact (pow_succ' P 110).symm.le.trans (d.scale (by decide))

theorem append_error {m : ℝ} {g z : G} {T : Matrix ι ι ℂ} (hm : m ≤ P)
    (bg : g ∈ V.sets (m*P^110)) (bz : z ∈ V.sets (P^110))
    (he : ((M g)ᴴ - T).opNorm ≤ m * (1/P^10)) :
    ((M (g*z))ᴴ - (extendModel V M P z)ᴴ * T).opNorm ≤ (m+1)*(1/P^10) := by
  have a := d.balls (by decide : (112:ℕ) ≤ 600000) (V.mono (d.suffix_radius hm) bg)
  have b := d.balls (by decide : (110:ℕ) ≤ 600000) bz
  have u : (M z)ᴴ ∈ unitaryGroup ι ℂ := Unitary.star_mem (d.unit (by decide) bz)
  rw [extend_eq (d.balls (by decide) bz)]
  apply (opNorm_sub_le_add_sub _ ((M z)ᴴ * (M g)ᴴ) _).trans
  rw [← Matrix.mul_sub,opNorm_unitary_mul u,← conjTranspose_mul,← conjTranspose_sub,
    opNorm_conjTranspose]
  exact (add_le_add (d.pair_error a b) he).trans_eq (by ring)

variable [Fintype G]

def tailLaw (d : LabelData V M P C) : List (Position V M P C) → Law (Matrix ι ι ℂ)
  | [] => Law.pure 1
  | p::ps => push (fun z => (extendModel V M P z)ᴴ) (d.shift p.H).law (d.tailLaw ps)

theorem tail_unit (ps : List (Position V M P C)) :
    ∀ U ∈ (d.tailLaw ps).support, U ∈ unitaryGroup ι ℂ := by
  induction ps with
  | nil =>
    intro U u
    rw [tailLaw,Law.support_pure,Finset.mem_singleton] at u
    rw [u]
    exact (unitaryGroup _ ℂ).one_mem
  | cons p ps ih =>
    rw [tailLaw]
    exact push_unitary _ (fun z => Unitary.star_mem (d.extended_unit z)) ih

theorem tail_witness {ps : List (Position V M P C)} (order : ps.Pairwise Position.Before)
    (len : (ps.length:ℝ) ≤ P) :
    ∀ U ∈ (d.tailLaw ps).support, ∃ g : G,
      g ∈ V.sets (ps.length * P^110) ∧
      ((M g)ᴴ - U).opNorm ≤ ps.length * (1/P^10) ∧
      ∀ p : Position V M P C, (∀ q ∈ ps, p.Before q) → g ∈ p.H ∧
        ∀ a, ⁅p.x a,g⁆ ∈ Subgroup.centralizer (p.D : Set G) := by
  induction ps with
  | nil =>
    intro U u
    rw [tailLaw,Law.support_pure,Finset.mem_singleton] at u
    refine ⟨1, V.one (by simp),?_,?_⟩
    · simp only [d.model.identity,u,conjTranspose_one,sub_self,opNorm_zero,List.length_nil,
        Nat.cast_zero,zero_mul,le_refl]
    · intro p _
      exact ⟨p.H.one_mem,fun a => by rw [commutatorElement_one_right]; exact Subgroup.one_mem _⟩
  | cons q ps ih =>
    intro U u
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp order
    rw [List.length_cons,Nat.cast_succ] at len
    have small : (ps.length:ℝ) ≤ P := by linarith
    rw [tailLaw] at u
    obtain ⟨z,hz,b⟩ := Law.mem_support_bind.mp u
    obtain ⟨T,hT,rfl⟩ := Law.mem_support_map.mp b
    obtain ⟨g,bg,he,hg⟩ := ih tail small T hT
    obtain ⟨jz,bz⟩ := (d.shift q.H).supp z hz
    have inq : g*z ∈ q.H := q.H.mul_mem (hg q before).1 jz
    rw [List.length_cons,Nat.cast_succ]
    refine ⟨g*z,?_,d.append_error small bg bz he,?_⟩
    · have p := d.pos
      rw [add_mul,one_mul]
      exact V.mul (by positivity) (by positivity) bg bz
    · intro p h
      have b := h q (by simp)
      exact ⟨b.1 inq,fun a => b.2.1 a _ inq⟩

theorem tail_close [Nonempty ι] {ps : List (Position V M P C)} {p : Position V M P C}
    (order : (p::ps).Pairwise Position.Before) (len : (ps.length:ℝ) ≤ P) :
    ∀ U ∈ (d.tailLaw ps).support, (hat U * omegaState (M ∘ p.x) (choi (p.τ.map M)) *
      (hat U)ᴴ - omegaState (M ∘ p.x) (choi (p.τ.map M))).traceNorm ≤ 1/P^6 := by
  intro U h
  obtain ⟨before,tail⟩ := List.pairwise_cons.mp order
  obtain ⟨g,bg,he,hg⟩ := d.tail_witness tail len U h
  obtain ⟨j,c⟩ := hg p before
  exact d.position_action p j (V.mono (d.suffix_radius len) bg) c (d.tail_unit ps U h) len he

end LabelData
end BabaiDiameter.LogLog.Quantum
