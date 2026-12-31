import BabaiDiameter.Cover.Draws
import BabaiDiameter.LogLog.ScreenTranslate

/-! Passing from a common right translate to a uniform subset in the third ball. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen.Radii
open BabaiDiameter.Testing (Scale)
open Real Matrix Finset Moments Conjugacy
variable {G : Type*} [Group G] {V : BallSystem G} {s : Scale} {R : ℝ}
  {T : Radii V s R} {x : G}

noncomputable def law (T : Radii V s R) := unifOn T.D T.d

theorem draws (ok : T.Regular) (hx : x ∈ T.X) {E : Finset G} (sub : E ⊆ T.D)
    (many : s.ζ*exp (-(2*s.W))*T.D.card ≤ E.card) :
    ∃ A : Finset G, ∃ a : A.Nonempty, A ⊆ V.sets (3*T.r) ∧ (A.card:ℝ) = exp s.h ∧
      exp (-(s.ζ*s.n)) ≤ ((unifOn A a).prod (unifOn A a)).pr
        (fun p => Hit E x (p.1⁻¹*p.2)) := by
  classical
  obtain ⟨k,hk,best⟩ := T.pick ok hx sub many
  refine ⟨T.data.A.image (fun g => g*k),T.data.a.image _,?_,?_,?_⟩
  · intro y hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    exact T.translated hg hk
  · rw [card_image_of_injective _ (show Function.Injective (fun g : G => g*k)
      from fun _ _ e => mul_right_cancel e),T.a_card]
  · rw [← Testing.Tests.unif_shift,Law.map_prod_map,Law.pr_map]
    exact best

theorem conj_dom (T : Radii V s R) (hx : x ∈ V.sets 2) {g : G} (hg : g ∈ T.D) :
    g⁻¹*x ∈ V.sets R ∧ g⁻¹*x*g ∈ V.sets R := by
  have pm := V.diff T.rp (by norm_num : (0:ℝ) ≤ 2) hg hx
  exact ⟨V.mono (by linarith only [T.room,T.r_one] : T.r+2 ≤ R) pm,
    V.mono (by linarith only [T.room,T.r_one] : T.r+2+T.r ≤ R)
      (V.mul (by linarith only [T.r_one] : 0 ≤ T.r+2) T.rp pm hg)⟩

end BabaiDiameter.LogLog.Screen.Radii
