import BabaiDiameter.Exceptional.Root
import BabaiDiameter.Exceptional.OrbitField
import CFSG.LieType.Chevalley.GraphFixedCommonBaseField

/-! A long orbit of the diagram automorphism supplies a rank-one torus. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

theorem orbit [Finite K] {t : TwistTag} {σ : K →+* K}
    (a : Fin t.foldedTag.rank) (h : Sections.Degree (graphFixedRootGroup t K σ) d) :
    Nat.card (orbitField t K σ a) ≤ 2*d^2+1 := by
  apply root (fixedOrbitX t K σ a) (fixedOrbitH t K σ a) _ _ (fixedOrbitX_injective a) _ h
  · intro x y
    have eq := orbitX_add (t:=t) σ a x y
    have val := congrArg Subtype.val eq
    exact Subtype.ext val
  · have eq := orbitX_zero t σ a
    have val := congrArg Subtype.val eq
    exact Subtype.ext val
  · intro u c
    have eq := orbitH_mul_orbitX_mul_inv t σ a u c
    have val := congrArg Subtype.val eq
    exact Subtype.ext val

theorem twisted_field [Finite K] (t : TwistTag) (c : Nat.card K = q^t.order)
    (σ : K →+* K) (h : ∀ x, σ x = x^q)
    (e : G ≃* graphFixedRootGroup t K σ) : Growth G 1 q := by
  obtain ⟨a,ha⟩ : ∃ a, (t.orbit a).card = t.order := by
    cases t <;> exact ⟨⟨0,by decide⟩,by decide⟩
  apply of_larger e _ (fun _ h => orbit a h)
  rw [full_field t a ha c σ h,c]
  exact Nat.le_self_pow (by cases t <;> decide) _

end BabaiDiameter.Exceptional
