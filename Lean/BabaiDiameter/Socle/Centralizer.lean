import BabaiDiameter.Socle.Radical

/-! Conjugation on the socle is faithful after removal of the soluble radical. -/
set_option autoImplicit false
namespace BabaiDiameter.Socle
open Subgroup
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B D N : Subgroup G}

variable [Finite G]
theorem Reduced.centralizer_eq (r : Reduced G) :
    centralizer (soc G : Set G) = ⊥ := by
  by_contra ne
  obtain ⟨A,a,l⟩ := exists_in ne
  apply r.nonabelian a
  exact le_centralizer_iff_isMulCommutative.mp
    (l.trans (centralizer_le (SetLike.coe_subset_coe.mpr (contained a))))

theorem Reduced.split (r : Reduced G) : Split (soc G) := by
  apply decompose (idempotent _)
  apply bot_unique
  intro x hx
  have m : x.val ∈ centralizer (soc G : Set G) :=
    mem_centralizer_iff.mpr (fun y hy =>
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hx ⟨y,hy⟩))
  rw [r.centralizer_eq] at m
  exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp m))

omit [Finite G] in
theorem ker_conj [A.Normal] :
    (MulAut.conjNormal (H:=A)).ker = centralizer (A : Set G) := by
  ext x
  rw [MonoidHom.mem_ker,mem_centralizer_iff]
  constructor
  · intro e y hy
    have t := MulAut.conjNormal_apply x (⟨y,hy⟩ : A)
    rw [e,MulAut.one_apply] at t
    exact (mul_inv_eq_iff_eq_mul.mp t.symm).symm
  · intro e
    apply MulEquiv.ext
    intro y
    apply Subtype.ext
    rw [MulAut.conjNormal_apply]
    exact mul_inv_eq_iff_eq_mul.mpr (e y.val y.property).symm

end BabaiDiameter.Socle
