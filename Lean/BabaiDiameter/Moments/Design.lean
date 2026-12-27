import BabaiDiameter.Moments.Five

/-! Independent coordinates and the mixed fourth moment identity. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {I : Type*} [Fintype I]

noncomputable def pairing (D : Finset I) (u v : I → ℂ) := ∑ i ∈ D, conj (u i)*v i
noncomputable def size (D : Finset I) (u : I → ℂ) := ∑ i ∈ D, ‖u i‖^2

structure DesignOn (D : Finset I) (μ : Law (I → ℂ)) : Prop where
  two : ∀ u v, cx μ (fun a => conj (a ⬝ᵥ u) * (a ⬝ᵥ v)) = pairing D u v
  four : ∀ u v w z, cx μ (fun a => conj (a ⬝ᵥ u) * (a ⬝ᵥ v) *
    (conj (a ⬝ᵥ w) * (a ⬝ᵥ z))) =
      pairing D u v * pairing D w z + pairing D u z * pairing D w v
  six : ∀ u, (μ.ex fun a => ‖a ⬝ᵥ u‖^6) ≤ 6*(size D u)^3

omit [Fintype I] in
theorem pairing_self (D : Finset I) (u : I → ℂ) : pairing D u u = (size D u:ℂ) := by
  simp only [pairing,size,norm_as_square,Complex.ofReal_sum]

namespace DesignOn
variable {D : Finset I} {μ : Law (I → ℂ)} (d : DesignOn D μ)
include d

theorem sq (u : I → ℂ) : (μ.ex fun a => ‖a ⬝ᵥ u‖^2) = size D u := by
  apply Complex.ofReal_injective
  rw [← cx_square,d.two,pairing_self]

theorem fourth (u : I → ℂ) : (μ.ex fun a => ‖a ⬝ᵥ u‖^4) = 2*(size D u)^2 := by
  have h := d.four u u u u
  have eq (z : ℂ) : conj z*z*(conj z*z) = (‖z‖^4 : ℝ) := by
    rw [norm_as_square,← Complex.ofReal_mul]
    congr 1
    ring
  simp only [eq,cx_real,pairing_self] at h
  apply Complex.ofReal_injective
  rw [h]
  push_cast
  ring

theorem sixth_update (u : I → ℂ) (b : ℂ) :
    (μ.ex fun a => five.ex fun z => ‖a ⬝ᵥ u+z*b‖^6) ≤ 6*(‖b‖^2 + size D u)^3 := by
  simp only [five_six,Law.ex_add,Law.ex_const,Law.ex_const_mul,d.fourth,d.sq]
  linarith only [d.six u,show 0 ≤ ‖b‖^6 by positivity]

theorem insert [DecidableEq I] (i : I) (hi : i ∉ D) :
    DesignOn (Insert.insert i D) (μ.bind fun a => five.map fun z => a+Pi.single i z) where
  two u v := by
    simp only [cx_bind,cx_map,add_dotProduct,single_dotProduct,five_two,cx_add,cx_const,d.two]
    simp only [pairing,sum_insert hi,add_comm]
  four u v w y := by
    simp only [cx_bind,cx_map,add_dotProduct,single_dotProduct,five_four,cx_add,cx_left,
      cx_const,d.two,d.four]
    simp only [pairing,sum_insert hi]
    ring
  six u := by
    simp only [Law.ex_bind,Law.ex_map,add_dotProduct,single_dotProduct,size,sum_insert hi]
    exact d.sixth_update u (u i)

end DesignOn

theorem exists_design_on (D : Finset I) : ∃ μ : Law (I → ℂ), DesignOn D μ := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨Law.pure 0,?_⟩
    constructor <;> intros <;> simp [cx_pure,pairing,size]
  | @insert i D hi ih =>
    obtain ⟨μ,h⟩ := ih
    exact ⟨_,h.insert i hi⟩

abbrev Design (μ : Law (I → ℂ)) := DesignOn univ μ

theorem exists_design (I : Type*) [Fintype I] : ∃ μ : Law (I → ℂ), Design μ :=
  exists_design_on _

end BabaiDiameter.Moments
