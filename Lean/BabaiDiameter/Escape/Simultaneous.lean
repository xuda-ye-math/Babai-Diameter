import BabaiDiameter.Escape.Matrix
import BabaiDiameter.Escape.Fraction

/-! Simultaneous escape for faithful matrix actions. -/
set_option autoImplicit false
namespace BabaiDiameter.Escape
open Motion Finset
open scoped commutatorElement
variable {G K I : Type*} [Group G] [Finite G] [Field K] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {n : ℕ} {t : ℝ}
  (ρ : G →* Matrix I I K) (faithful : Function.Injective ρ)
  (tp : 0 ≤ t) (gen : Subgroup.closure (V.sets t : Set G) = ⊤)
include faithful tp gen

theorem preserve (x : Fin n → G) (z g : G) (E : Finset (Fin n))
    (good : ∀ i ∈ E, ⁅x i,g*z*g⁻¹⁆ ≠ 1) :
    ∃ h ∈ V.sets (((Fintype.card I:ℝ)^2)^E.card*t), ∀ i ∈ E, ⁅x i,h*z*h⁻¹⁆ ≠ 1 := by
  have ok (i : E) := (test_nonzero ρ faithful _ _ _).mp (good i i.property)
  choose p hp using ok
  obtain ⟨h,hh,hn⟩ := short_tests V tp gen (entry ρ z) (fun i : E => test ρ (x i) z (p i))
    (fun a i => translate ρ _ _ _ a) hp
  rw [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,← sq] at hh
  exact ⟨h,hh,fun i hi => (test_nonzero ρ faithful _ _ _).mpr ⟨_,hn ⟨i,hi⟩⟩⟩

theorem simultaneous (hit : Frequent G) [Nonempty I] (n : ℕ) :
    Simultaneous V n (((Fintype.card I:ℝ)^2)^n*t) := by
  intro x nx z nz
  obtain ⟨g,E,many,good⟩ := hit.list x nx z nz
  obtain ⟨h,hh,ok⟩ := preserve ρ faithful tp gen x z g E good
  have lower : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α:=I)
  have le : E.card ≤ n := (card_le_univ E).trans_eq (Fintype.card_fin n)
  exact ⟨h,V.mono (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ lower) le) tp)
    hh,E,many,ok⟩

end BabaiDiameter.Escape
