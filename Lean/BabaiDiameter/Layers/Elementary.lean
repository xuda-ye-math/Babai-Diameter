import BabaiDiameter.Layers.Chief

/-! A minimal nontrivial normal subgroup of a finite soluble group is elementary abelian. -/
set_option autoImplicit false
namespace BabaiDiameter.Layers
open Subgroup Real
open scoped commutatorElement
variable {G : Type*} [Group G]

variable {A : Subgroup G} (a : Layers.Minimal A) [Group.IsSolvable G]
include a

theorem Minimal.abelian : IsMulCommutative A := by
  have n := a.normal
  have lt := Group.IsSolvable.commutator_lt_of_ne_bot a.nonzero
  apply commutator_self_eq_bot_iff.mp
  by_contra ne
  exact lt.not_ge (a.minimal _ (commutator_normal _ _) lt.le ne)

theorem Minimal.elementary [Finite G] : ∃ p : ℕ, p.Prime ∧ ∀ x : A, x^p = 1 := by
  have non := A.nontrivial_iff_ne_bot.mpr a.nonzero
  have size : Nat.card A ≠ 1 := fun eq =>
    not_subsingleton A (Nat.card_eq_one_iff_unique.mp eq).1
  obtain ⟨p,pr,dvd⟩ := Nat.exists_prime_and_dvd size
  have : Fact p.Prime := ⟨pr⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p dvd
  have ab := le_centralizer_iff_isMulCommutative.mpr a.abelian
  let L : Subgroup G :=
    { carrier := {g | g ∈ A ∧ g^p = 1}
      one_mem' := ⟨A.one_mem,one_pow _⟩
      mul_mem' := by
        rintro y z ⟨hy,ey⟩ ⟨hz,ez⟩
        have comm : Commute y z := mem_centralizer_iff.mp (ab hz) y hy
        exact ⟨A.mul_mem hy hz,by rw [comm.mul_pow,ey,ez,one_mul]⟩
      inv_mem' := by
        rintro y ⟨hy,ey⟩
        exact ⟨A.inv_mem hy,by rw [inv_pow,ey,inv_one]⟩ }
  have n : L.Normal := by
    constructor
    rintro y ⟨hy,ey⟩ g
    refine ⟨a.normal.conj_mem y hy g,?_⟩
    rw [← MulAut.conj_apply,← map_pow,ey,map_one]
  have nz : L ≠ ⊥ := by
    intro h
    have kp : x^p = 1 := by rw [← hx,pow_orderOf_eq_one]
    have mem : x.val ∈ L := ⟨x.property,congrArg Subtype.val kp⟩
    rw [h] at mem
    exact pr.ne_one (hx.symm.trans (orderOf_eq_one_iff.mpr (Subtype.ext (mem_bot.mp mem))))
  refine ⟨p,pr,fun y => Subtype.ext ?_⟩
  exact (show y.val ∈ L from a.minimal L n (fun _ h => h.1) nz y.property).2


end BabaiDiameter.Layers
