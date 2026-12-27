import BabaiDiameter.Foundations.Balls

/-! The group-theoretic input to the movement estimate. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Finset
open scoped commutatorElement
variable {G : Type*} [Group G] {V : BallSystem G} {n : ℕ} {t r : ℝ}

def Simultaneous (V : BallSystem G) (n : ℕ) (t : ℝ) : Prop :=
  ∀ (x : Fin n → G), (∀ i, x i ≠ 1) → ∀ z : G, z ≠ 1 →
    ∃ l ∈ V.sets t, ∃ E : Finset (Fin n), (n:ℝ)/10^40 ≤ E.card ∧
      ∀ i ∈ E, ⁅x i,l*z*l⁻¹⁆ ≠ 1

theorem Simultaneous.mono (sim : Simultaneous V n t) (le : t ≤ r) :
    Simultaneous V n r := by
  intro x nx z nz
  obtain ⟨l,hl,rest⟩ := sim x nx z nz
  exact ⟨l,V.mono le hl,rest⟩

theorem Simultaneous.single (sim : Simultaneous V n t) (np : (0:ℝ) < n)
    {x y : G} (nx : x ≠ 1) (ny : y ≠ 1) :
    ∃ l ∈ V.sets t, ⁅x,l*y*l⁻¹⁆ ≠ 1 := by
  obtain ⟨l,hl,E,many,good⟩ := sim (fun _ => x) (fun _ => nx) y ny
  have pos : 0 < (E.card:ℝ) := lt_of_lt_of_le (by positivity) many
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  exact ⟨l,hl,good i hi⟩

end BabaiDiameter.Motion
