import BabaiDiameter.LogLog.FrozenOrbitProfile
import BabaiDiameter.LogLog.FrozenLength

/-! The common test profile allows initial generators of length up to
Z to the twentieth power. This covers the supplied derived-length bound. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real
open scoped Classical

variable {G I : Type} [Group G] {T : Finset G} {Z R t j m : ℕ}
  {C B H : Subgroup G} {l : G → ℝ}
attribute [local instance] additiveComm

variable [Finite G] [C.Normal] [IsMulCommutative C] {X : Set (Additive C)}

theorem orbit_length (geom : Geometry (wordBalls T) l)
    (large : 10^10 ≤ Z) (size : log (Nat.card G) ≤ (Z:ℝ))
    (init : ∀ x ∈ X, l x.toMul.val ≤ (Z:ℝ)^20) (bound : m ≤ 2*Z^190)
    (x : Additive C) (test : ∀ ψ ∈ tests Z T (orbitAction C) X m, ‖ψ x‖ < 1/8) :
    l x.toMul.val ≤ (Z:ℝ)^276 := by
  let Y := {y | ∃ t ∈ X, ∃ g ∈ ball T (m:ℝ), orbitAction C g t = y}
  have big : (100:ℝ) ≤ Z := by exact_mod_cast (show 100 ≤ Z by omega)
  have one : (1:ℝ) ≤ Z := by linarith only [big]
  have small : (Z:ℝ)⁻¹^40 < 1/2 := by
    rw [inv_pow,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num)
      (lt_of_lt_of_le (by linarith only [big] : (2:ℝ) < Z) (le_self_pow₀ one (by decide)))
  have pass (ψ : Additive C →+ AddCircle (1:ℝ)) (h : ∀ y ∈ Y, ‖ψ y‖ ≤ (Z:ℝ)⁻¹^40) :
      ‖ψ x‖ < 1/8 := test ψ (fun t ht g hg => h _ ⟨t,ht,g,hg,rfl⟩)
  obtain ⟨w,letters,sum,len⟩ := short_sums big (additive_size C size) Y x (by positivity) small pass
  let f (y : Additive C) := l y.toMul.val
  have cost (y : Additive C) (hy : y ∈ Y) : f y ≤ (Z:ℝ)^191 := by
    obtain ⟨t,ht,g,hg,rfl⟩ := hy
    unfold f
    rw [orbitAction_value,pow_succ' (Z:ℝ) 190]
    have le := (geom.mem g _ (Nat.cast_nonneg m)).mp hg
    have hi : (m:ℝ) ≤ 2*(Z:ℝ)^190 := by exact_mod_cast bound
    apply (geom.conj _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right big (by positivity))
    linarith only [init t ht,le,hi,pow_le_pow_right₀ one (by decide : 20 ≤ 190),
      show 0 ≤ (Z:ℝ)^190 by positivity]
  have piece (y : Additive C) (hy : y ∈ w) : f y ≤ (Z:ℝ)^191 := by
    rcases letters y hy with h | h
    · exact cost y h
    · rw [show f y = f (-y) from (geom.inv y.toMul.val).symm]
      exact cost _ h
  have sub (x y : Additive C) : f (x+y) ≤ f x + f y := geom.subadd _ _
  rw [← sum]
  apply (pieces (short:=f) geom.zero sub w piece).trans
  rw [inv_pow (Z:ℝ) 40,inv_inv,← pow_mul,← pow_add] at len
  apply (mul_le_mul_of_nonneg_right len (by positivity)).trans
  rw [← pow_add]

theorem profile_kernel (geom : Geometry (wordBalls T) l) (adm : Admissible T)
    (large : 10^10 ≤ Z) (size : log (Nat.card G) ≤ (Z:ℝ))
    (init : ∀ x ∈ X, l x.toMul.val ≤ (Z:ℝ)^20) :
    ∃ m : ℕ, Z^190 ≤ m ∧
      (∀ g, ∀ x ∈ kernel Z T (orbitAction C) X m, orbitAction C g x ∈ kernel Z T (orbitAction C) X m) ∧
      ∀ x, (∀ ψ ∈ tests Z T (orbitAction C) X m, ‖ψ x‖ < 1/8) → l x.toMul.val ≤ (Z:ℝ)^276 := by
  obtain ⟨m,lo,hi,same⟩ := plateau large (additive_size C size)
    (kernel_mono (Z:=Z) (S:=T) (a:=orbitAction C) (X:=X))
  exact ⟨m,lo,stable_kernel adm.generates orbitAction_mul orbitAction_one same,
    orbit_length geom large size init hi⟩

end BabaiDiameter.LogLog.Frozen
