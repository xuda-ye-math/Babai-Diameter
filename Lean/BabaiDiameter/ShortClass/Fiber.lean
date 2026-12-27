import BabaiDiameter.Foundations.Balls

/-! A commutator fiber embeds in any set covering the short centralizer. -/
set_option autoImplicit false
namespace BabaiDiameter.ShortClass
open Module Real Finset
open scoped commutatorElement

variable {G : Type*} [Group G] [DecidableEq G] {B : BallSystem G} {r R : ℝ} {x : G}

omit [DecidableEq G] in
theorem equal {a b : G} (e : ⁅a,x⁆ = ⁅b,x⁆) : a⁻¹*b*x = x*(a⁻¹*b) := by
  simp only [commutatorElement_def] at e
  have h := mul_right_cancel e
  calc
    a⁻¹*b*x = a⁻¹*(b*x*b⁻¹)*b := by group
    _ = a⁻¹*(a*x*a⁻¹)*b := by rw [h]
    _ = x*(a⁻¹*b) := by group

theorem fiber (hr : 0 ≤ r) (le : 2*r ≤ R) {C : Finset G}
    (cover : ∀ g ∈ B.sets R, g*x = x*g → g ∈ C) :
    (B.sets r).card ≤ C.card * ((B.sets r).image fun g => ⁅g,x⁆).card := by
  apply card_le_mul_card_image
  intro d hd
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  refine card_le_card_of_injOn (fun b => a⁻¹*b) ?_ (mul_right_injective _).injOn
  intro b hb
  obtain ⟨h,e⟩ := mem_filter.mp hb
  exact cover _ (B.mono (by linarith : r+r ≤ R) (B.diff hr hr ha h)) (equal e.symm)

theorem log_fiber (hr : 0 ≤ r) (le : 2*r ≤ R) {C : Finset G}
    (cover : ∀ g ∈ B.sets R, g*x = x*g → g ∈ C) :
    log (B.sets r).card ≤ log C.card + log ((B.sets r).image (fun g => ⁅g,x⁆)).card := by
  have c : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr
    ⟨1,cover 1 (B.one (by linarith)) (by rw [one_mul,mul_one])⟩)
  have p : 0 < (((B.sets r).image (fun g => ⁅g,x⁆)).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ((card_pos.mp (B.positive hr)).image _))
  rw [← log_mul c.ne' p.ne']
  exact log_le_log (Nat.cast_pos.mpr (B.positive hr)) (by exact_mod_cast fiber hr le cover)


end BabaiDiameter.ShortClass
