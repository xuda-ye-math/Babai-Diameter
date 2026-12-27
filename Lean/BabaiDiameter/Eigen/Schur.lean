import BabaiDiameter.Eigen.Minimal
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! Scalar centralizers and a common eigenvector for commuting actions. -/
set_option autoImplicit false
namespace BabaiDiameter.Eigen
open Module Submodule OrbitSize Natural
variable {I G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

variable (ρ : G →* (V ≃ₗ[K] V))

def Scalar (g : G) : Prop := ∃ a : K, ∀ v : V, ρ g v = a • v

theorem scalar_commute {g h : G} (inj : Function.Injective ρ) (sc : Scalar ρ g) :
    h*g = g*h := by
  apply inj
  obtain ⟨t,ht⟩ := sc
  apply LinearEquiv.ext
  intro x
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,ht,ht,map_smul]

variable [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V]

theorem schur (irr : Irreducible ρ) (z : G) (comm : ∀ g, z*g = g*z) :
    Scalar ρ z := by
  obtain ⟨t,ht⟩ := Module.End.exists_eigenvalue (endHom ρ z)
  obtain ⟨v,hv⟩ := ht.exists_hasEigenvector
  have act : ρ z v = t • v := hv.apply_eq_smul
  have eq : endHom ρ z = t • LinearMap.id := by
    apply LinearMap.ext_on (irr v hv.2)
    rintro _ ⟨g,rfl⟩
    change ρ z (ρ g v) = t • ρ g v
    rw [← mul_apply_eq_comp,← map_mul,comm,map_mul,mul_apply_eq_comp,act,map_smul]
  exact ⟨t,fun x => LinearMap.congr_fun eq x⟩

theorem common [IsMulCommutative G] :
    ∃ χ : G → K, ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = χ g • v := by
  obtain ⟨U,_,ne,h,irr⟩ := minimal ρ top_ne_bot (fun _ => Mixing.act_top _ _)
  have : Nontrivial U := finrank_pos_iff.mp (one_le_finrank_iff.mpr ne)
  choose χ eq using fun g => schur (onSpace ρ h) irr g (fun a => mul_comm' g a)
  obtain ⟨v,nv⟩ := exists_ne (0:U)
  exact ⟨χ,v,fun e => nv (Subtype.ext e),fun g => congrArg U.subtype (eq g v)⟩

end BabaiDiameter.Eigen
