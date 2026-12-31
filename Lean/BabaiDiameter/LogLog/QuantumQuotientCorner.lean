import BabaiDiameter.LogLog.Approx

/-! A short lift and the inverse of a short lift of the inverse give
two compressions. Their average is compatible with the adjoint. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {G Q K J : Type} [Group G] [Group Q] [Fintype K] [DecidableEq K]
  [Fintype J] [DecidableEq J] {V : BallSystem G} {q : G →* Q} {Ω : Finset Q}
  {L : G → Matrix K K ℂ} {W : Matrix K J ℂ} {r ε : ℝ}

structure QuotientCorner (V : BallSystem G) (q : G →* Q) (Ω : Finset Q)
    (L : G → Matrix K K ℂ) (W : Matrix K J ℂ) (r ε : ℝ) where
  radius : 0 ≤ r
  model : LocalModel (V.sets (3*r)) ε L
  iso : Wᴴ * W = 1
  image : ∀ x, x ∈ Ω ↔ ∃ a ∈ V.sets r, q a = x
  error : ∀ a ∈ V.sets r, (L a * W - W * (Wᴴ * L a * W)).opNorm ≤ ε
  kernel : ∀ a ∈ V.sets (3*r), q a = 1 → ((L a - 1) * W).opNorm ≤ ε

namespace QuotientCorner

variable (d : QuotientCorner V q Ω L W r ε)

include d in
theorem one : 1 ∈ Ω :=
  (d.image _).mpr ⟨1,V.one d.radius,map_one q⟩

include d in
theorem inv (x : Q) (hx : x ∈ Ω) : x⁻¹ ∈ Ω := by
  obtain ⟨a,h,rfl⟩ := (d.image _).mp hx
  exact (d.image _).mpr ⟨a⁻¹,V.inv h,map_inv q _⟩

open scoped Classical in
def rep (x : Q) : G :=
  if x = 1 then 1 else if h : x ∈ Ω then ((d.image _).mp h).choose else 1

theorem rep_one : d.rep 1 = 1 := by simp [rep]

theorem lift (x : Q) (hx : x ∈ Ω) : d.rep x ∈ V.sets r ∧ q (d.rep x) = x := by
  classical
  by_cases a : x = 1
  · subst x
    rw [d.rep_one]
    exact ⟨V.one d.radius,map_one q⟩
  · rw [rep,ite_eq_right a,dite_eq_left hx]
    exact ((d.image _).mp hx).choose_spec

def compressedLift (a : G) := Wᴴ * L a * W

def symm (x : Q) :=
  (1/2:ℂ) • (compressedLift (W:=W) (L:=L) (d.rep x) +
    compressedLift (W:=W) (L:=L) (d.rep x⁻¹)⁻¹)

include d in
theorem short {a : G} (ha : a ∈ V.sets r) : a ∈ V.sets (3*r) :=
  V.mono (by linarith only [d.radius]) ha

include d in
theorem lift_op {a : G} (ha : a ∈ V.sets r) :
    (compressedLift (W:=W) (L:=L) a).opNorm ≤ 1 := by
  have hw := opNorm_le_one_of_isometry d.iso
  exact opNorm_mul_le_one (opNorm_mul_le_one ((opNorm_conjTranspose W).trans_le hw)
    (opNorm_le_one_of_unitary (d.model.unitary _ (d.short ha)))) hw

include d in
theorem lift_star {a : G} (ha : a ∈ V.sets r) :
    compressedLift (W:=W) (L:=L) a⁻¹ = (compressedLift (W:=W) (L:=L) a)ᴴ := by
  simp only [compressedLift,d.model.adjoint a (d.short ha),conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [DecidableEq K] [DecidableEq J] [Fintype K] [Fintype J] in
private theorem midpoint (A : Matrix K J ℂ) : (1/2:ℂ) • (A + A) = A := by
  rw [smul_add,← add_smul,show (1/2:ℂ)+1/2 = 1 by norm_num,one_smul]

omit [DecidableEq K] [DecidableEq J] in
private theorem midpoint_op {A B : Matrix K J ℂ} (a : A.opNorm ≤ ε) (b : B.opNorm ≤ ε) :
    ((1/2:ℂ) • (A+B)).opNorm ≤ ε := by
  rw [opNorm_smul,norm_div,norm_one,Complex.norm_ofNat]
  linarith only [opNorm_add_le A B,a,b]

theorem id : d.symm 1 = 1 := by
  rw [symm,inv_one,d.rep_one,inv_one,midpoint,compressedLift,d.model.identity,
    Matrix.mul_one,d.iso]

theorem adjoint (x : Q) (hx : x ∈ Ω) : d.symm x⁻¹ = (d.symm x)ᴴ := by
  rw [symm,symm,inv_inv,conjTranspose_smul,conjTranspose_add,
    ← d.lift_star (d.lift x hx).1,← d.lift_star (V.inv (d.lift _ (d.inv _ hx)).1),
    inv_inv,add_comm]
  simp

theorem contract (x : Q) (hx : x ∈ Ω) : (d.symm x).opNorm ≤ 1 :=
  midpoint_op (d.lift_op (d.lift x hx).1) (d.lift_op (V.inv (d.lift _ (d.inv _ hx)).1))

include d in
theorem change_lift {a b : G} (ha : a ∈ V.sets (2*r)) (hb : b ∈ V.sets r)
    (eq : q a = q b) :
    (L a * W - L b * W).opNorm ≤ 2*ε := by
  have ha' : a ∈ V.sets (3*r) := V.mono (by linarith only [d.radius]) ha
  have hk : b⁻¹*a ∈ V.sets (3*r) := V.mono (by linarith : r + 2*r ≤ 3*r)
    (V.diff d.radius (by linarith only [d.radius]) hb ha)
  have eq' : q (b⁻¹*a) = 1 := by rw [map_mul,map_inv,eq,inv_mul_cancel]
  have app := d.model.approx b (d.short hb) _ hk (by rwa [mul_inv_cancel_left])
  rw [mul_inv_cancel_left] at app
  apply (opNorm_sub_le_add_sub _ (L b * L (b⁻¹*a) * W) _).trans
  rw [← Matrix.sub_mul,Matrix.mul_assoc,← Matrix.mul_sub,opNorm_unitary_mul
    (d.model.unitary _ (d.short hb)),two_mul]
  refine add_le_add ((opNorm_mul_le_left _ (opNorm_le_one_of_isometry d.iso)).trans app) ?_
  simpa only [Matrix.sub_mul,Matrix.one_mul] using d.kernel _ hk eq'

include d in
theorem aligned_lift {a b : G} (ha : a ∈ V.sets (2*r)) (hb : b ∈ V.sets r)
    (eq : q a = q b) :
    (L a * W - W * compressedLift (L:=L) (W:=W) b).opNorm ≤ 3*ε := by
  apply (opNorm_sub_le_add_sub _ (L b * W) _).trans
  exact (add_le_add (d.change_lift ha hb eq) (d.error b hb)).trans_eq (by ring)

theorem aligned {a : G} (ha : a ∈ V.sets (2*r)) (hq : q a ∈ Ω) :
    (L a * W - W * d.symm (q a)).opNorm ≤ 3*ε := by
  obtain ⟨hu,eu⟩ := d.lift _ hq
  obtain ⟨hv,ev⟩ := d.lift _ (d.inv _ hq)
  have e : q a = q (d.rep (q a)⁻¹)⁻¹ := by rw [map_inv,ev,inv_inv]
  have b := midpoint_op (d.aligned_lift ha hu eu.symm) (d.aligned_lift ha (V.inv hv) e)
  rw [sub_add_sub_comm,smul_sub,midpoint] at b
  rw [symm,Matrix.mul_smul,Matrix.mul_add]
  exact b

end QuotientCorner
end BabaiDiameter.LogLog.Quantum
