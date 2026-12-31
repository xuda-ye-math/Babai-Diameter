import BabaiDiameter.LogLog.ShiftSpaceShift

/-! The two shifts of each generator are inverse. Extend the action to all words. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.ShiftSpace
open Matrix
variable {M I : Type} [DecidableEq I]

theorem letters_commute {A : Type} [Monoid A] (T : FreeGroup I →* A) (a : A)
    (h : ∀ x : I × Bool, Commute a (T (FreeGroup.mk [x]))) (u : FreeGroup I) :
    Commute a (T u) := by
  have aux (l : List (I × Bool)) : Commute a (T (FreeGroup.mk l)) := by
    induction l with
    | nil =>
      change Commute a (T 1)
      rw [map_one]
      exact Commute.one_right _
    | cons x l ih =>
      change Commute a (T (FreeGroup.mk [x] * FreeGroup.mk l))
      rw [map_mul]
      exact (h x).mul_right ih
  simpa only [FreeGroup.mk_toWord] using aux u.toWord

namespace Block.Stable
variable [AddCommGroup M] [Finite M] {d : Input M I} {n : ℕ}
  {B : Block d n} (h : B.Stable)

noncomputable def generator (x : I) : (Matrix (Fin n) (Fin n) ℚ)ˣ := by
  have a : len (FreeGroup.of x) ≤ 1 := by rw [len, FreeGroup.toWord_of]; exact le_rfl
  have b : len (FreeGroup.of x)⁻¹ ≤ 1 := by rw [len_inv]; exact a
  exact ⟨B.step (FreeGroup.of x), B.step (FreeGroup.of x)⁻¹,
    by rw [← h.mul a b, mul_inv_cancel, B.step_one],
    by rw [← h.mul b a, inv_mul_cancel, B.step_one]⟩

noncomputable def T : FreeGroup I →* Matrix (Fin n) (Fin n) ℚ :=
  (Units.coeHom _).comp (FreeGroup.lift h.generator)

theorem letter (x : I × Bool) : h.T (FreeGroup.mk [x]) = B.step (FreeGroup.mk [x]) := by
  rw [T, MonoidHom.comp_apply, FreeGroup.lift_mk]
  rcases x with ⟨x, _ | _⟩ <;> simp only [List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one] <;> rfl

theorem commutes (u v : FreeGroup I) : Commute (h.T u) (h.T v) := by
  apply letters_commute
  intro y
  apply Commute.symm
  apply letters_commute
  intro x
  rw [h.letter, h.letter]
  exact h.commute (len_mk [y]) (len_mk [x])

theorem on_rows (u : FreeGroup I) (x : d.Row) (hx : len x.2 + len u ≤ d.radius (n + 1)) :
    B.coords x ᵥ* h.T u = B.coords (post x u) := by
  have aux (l : List (I × Bool)) (y : d.Row) (le : len y.2 + l.length ≤ d.radius (n + 1)) :
      B.coords y ᵥ* h.T (FreeGroup.mk l) = B.coords (post y (FreeGroup.mk l)) := by
    induction l generalizing y with
    | nil =>
      change B.coords y ᵥ* h.T 1 = B.coords (post y 1)
      simp [post]
    | cons a l ih =>
      have la : len (FreeGroup.mk [a]) ≤ 1 := len_mk [a]
      have lt : len (post y (FreeGroup.mk [a])).2 ≤ len y.2 + 1 :=
        (len_mul _ _).trans (Nat.add_le_add_left la _)
      rw [List.length_cons] at le
      change B.coords y ᵥ* h.T (FreeGroup.mk [a] * FreeGroup.mk l) =
        B.coords (post y (FreeGroup.mk [a] * FreeGroup.mk l))
      rw [map_mul, ← vecMul_vecMul, h.letter, h.row la _ (by omega), ih _ (by omega), post_mul]
  simpa only [FreeGroup.mk_toWord] using aux u.toWord x hx

theorem on_cols (u : FreeGroup I) (c : d.Col) (hc : len c.2 + len u ≤ d.radius (n + 1)) :
    h.T u *ᵥ B.value c = B.value (pre u c) := by
  have aux (l : List (I × Bool)) (le : len c.2 + l.length ≤ d.radius (n + 1)) :
      h.T (FreeGroup.mk l) *ᵥ B.value c = B.value (pre (FreeGroup.mk l) c) := by
    induction l with
    | nil =>
      change h.T 1 *ᵥ B.value c = B.value (pre 1 c)
      simp [pre]
    | cons a l ih =>
      have la : len (FreeGroup.mk [a]) ≤ 1 := len_mk [a]
      have lt : len (pre (FreeGroup.mk l) c).2 ≤ l.length + len c.2 :=
        (len_mul _ _).trans (Nat.add_le_add_right (len_mk l) _)
      rw [List.length_cons] at le
      change h.T (FreeGroup.mk [a] * FreeGroup.mk l) *ᵥ B.value c =
        B.value (pre (FreeGroup.mk [a] * FreeGroup.mk l) c)
      rw [map_mul, ← mulVec_mulVec, ih (by omega), h.letter, h.column la _ (by omega), pre_mul]
  simpa only [FreeGroup.mk_toWord] using aux u.toWord hc

end Block.Stable
end BabaiDiameter.LogLog.ShiftSpace
