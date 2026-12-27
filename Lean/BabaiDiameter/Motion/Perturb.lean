import BabaiDiameter.Motion.Model

/-! Perturbation of a four-factor product in operator norm. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Matrix Balance
variable {I : Type*} [Fintype I] [DecidableEq I]
  {A B H U : Matrix I I ℂ}

theorem rot_unit (h : H ∈ unitaryGroup I ℂ) (a : A ∈ unitaryGroup I ℂ) :
    rot H A ∈ unitaryGroup I ℂ := mul_mem (mul_mem h a) (adj h)

theorem rot_lip (h : H ∈ unitaryGroup I ℂ) (u : U ∈ unitaryGroup I ℂ)
    (a : A ∈ unitaryGroup I ℂ) (b : B ∈ unitaryGroup I ℂ) :
    (rot H A - rot U B).opNorm ≤ 2*(H-U).opNorm + (A-B).opNorm := by
  apply (opNorm_mul_sub_mul_le (opNorm_le_one_of_unitary (mul_mem u b))
    (opNorm_le_one_of_unitary (adj h))).trans
  rw [← conjTranspose_sub,opNorm_conjTranspose]
  exact (add_le_add_left (opNorm_mul_sub_mul_le (opNorm_le_one_of_unitary u)
    (opNorm_le_one_of_unitary a)) _).trans_eq (by ring)

theorem bracket_lip (h : H ∈ unitaryGroup I ℂ) (u : U ∈ unitaryGroup I ℂ)
    (a : A ∈ unitaryGroup I ℂ) (b : B ∈ unitaryGroup I ℂ) :
    (bracket H A - bracket U B).opNorm ≤ 2*(H-U).opNorm + 2*(A-B).opNorm := by
  apply (opNorm_mul_sub_mul_le (opNorm_le_one_of_unitary (rot_unit u b))
    (opNorm_le_one_of_unitary (adj a))).trans
  rw [← conjTranspose_sub,opNorm_conjTranspose]
  exact (add_le_add_left (rot_lip h u a b) _).trans_eq (by ring)

open scoped commutatorElement
variable {G : Type*} [Group G] {M : G → Matrix I I ℂ}
  {Ω : Finset G} {ε t r s : ℝ} {x y : G}
  (V : BallSystem G) (h : LocalModel Ω ε M)
include h

theorem approx_conjugation (tp : 0 ≤ t) (dom : V.sets (3*t) ⊆ Ω)
    (hx : x ∈ V.sets t) (hy : y ∈ V.sets t) (u : U ∈ unitaryGroup I ℂ)
    (err : (M x-U).opNorm ≤ r) :
    (M (x*y*x⁻¹) - rot U (M y)).opNorm ≤ 2*ε+2*r := by
  have sub := (V.mono (by linarith : t ≤ 3*t)).trans dom
  have a := h.unitary _ (sub hy)
  apply (opNorm_sub_le_add_sub _ (rot (M x) (M y)) _).trans
  have lip := rot_lip (h.unitary _ (sub hx)) u a a
  rw [sub_self,opNorm_zero,add_zero] at lip
  exact add_le_add (conjugation V h tp dom hx hy)
    (lip.trans (mul_le_mul_of_nonneg_left err (by norm_num)))

theorem approx_bracket (tp : 0 ≤ t) (dom : V.sets (4*t) ⊆ Ω)
    (hx : x ∈ V.sets t) (hy : y ∈ V.sets t) (u : U ∈ unitaryGroup I ℂ)
    (b : B ∈ unitaryGroup I ℂ) (ex : (M x-U).opNorm ≤ r) (ey : (M y-B).opNorm ≤ s) :
    (M ⁅x,y⁆-1).frobeniusNorm ≤
      (3*ε+2*r+2*s)*Real.sqrt (Fintype.card I) +
      ((U-1)*(B-1)-(B-1)*(U-1)).frobeniusNorm := by
  have sub := (V.mono (by linarith : t ≤ 4*t)).trans dom
  rw [← bracket_deviation u b]
  apply frob_of_op
  apply (opNorm_sub_le_add_sub _ (bracket (M x) (M y)) _).trans
  rw [add_assoc]
  refine add_le_add (commutator V h tp dom hx hy)
    ((bracket_lip (h.unitary _ (sub hx)) u (h.unitary _ (sub hy)) b).trans ?_)
  exact add_le_add (by gcongr) (by gcongr)

end BabaiDiameter.Motion
