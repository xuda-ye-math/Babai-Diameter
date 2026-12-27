import BabaiDiameter.Eigen.Values
import BabaiDiameter.Eigen.Schur
import BabaiDiameter.Layers.Join

/-! Bounding a class-two group modulo its scalar center by the endomorphism dimension. -/
set_option autoImplicit false
namespace BabaiDiameter.Eigen
open Module Submodule OrbitSize Natural
variable {I G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

open Subgroup
open scoped commutatorElement
variable {D : Subgroup G} {ρ : G →* (V ≃ₗ[K] V)}

theorem cancel {a b d : G} (e : ⁅d,a⁆ = ⁅d,b⁆) : d*(a⁻¹*b) = a⁻¹*b*d := by
  have k := congrArg (fun x => a⁻¹*x⁻¹*d*b) e
  simp only [commutatorElement_def] at k
  group at k
  simpa only [zpow_neg_one,mul_assoc] using k

theorem conjugate {y d : G} {t : K} (e : ∀ v, ρ ⁅d,y⁆ v = t • v) :
    (ρ d).conj (endHom ρ y) = t • endHom ρ y := by
  ext v
  change ρ d (ρ y ((ρ d)⁻¹ v)) = t • ρ y v
  rw [← e,← map_inv,← mul_apply_eq_comp,← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,
    ← map_mul,← map_mul,commutatorElement_def]
  group

theorem size [Finite G] [FiniteDimensional K V] [Nontrivial V] [D.Normal]
    (inj : Function.Injective ρ) (two : Layers.Two D)
    (sc : ∀ z ∈ centralizer (D : Set G), Scalar ρ z) :
    Nat.card (D.map (QuotientGroup.mk' (centralizer (D : Set G)))) ≤ (finrank K V)^2 := by
  let f := QuotientGroup.mk' (centralizer (D : Set G))
  let A := D.map f
  choose r hr eq using fun x : A => Subgroup.mem_map.mp x.property
  choose χ act using fun (x : A) (d : D) =>
    sc _ (two (commutator_mem_commutator d.property (hr x)))
  have sep : Function.Injective χ := by
    intro x y h
    apply Subtype.ext
    rw [← eq,← eq]
    apply QuotientGroup.eq.mpr
    apply Subgroup.mem_centralizer_iff.mpr
    intro d hd
    apply cancel
    apply inj
    apply LinearEquiv.ext
    intro v
    exact (act x ⟨d,hd⟩ v).trans (by rw [h]; exact (act y ⟨d,hd⟩ v).symm)
  have nz (x : A) : endHom ρ (r x) ≠ 0 := by
    obtain ⟨v,hv⟩ := exists_ne (0:V)
    intro zero
    apply hv
    apply (ρ (r x)).injective
    rw [map_zero]
    exact LinearMap.congr_fun zero v
  have e := lines (fun d : D => (ρ d).conj.toLinearMap) χ sep _ nz
    (fun x d => conjugate (act x d))
  simpa only [Module.End,finrank_linearMap,pow_two] using e

end BabaiDiameter.Eigen
