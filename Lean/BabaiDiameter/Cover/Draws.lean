import BabaiDiameter.Cover.Fraction

/-! Passing from a common right translate to a uniform subset in the third ball. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Tests
open Real Matrix Finset Moments Conjugacy
variable {G : Type*} [Group G] {V : BallSystem G} {s : Scale} {R : ℝ}
  {T : Tests V s R} {x : G}

theorem unif_shift [DecidableEq G] {A : Finset G} (a : A.Nonempty) (k : G) :
    (unifOn A a).map (fun y => y*k) = unifOn (A.image (fun y => y*k)) (a.image _) := by
  have inj : Function.Injective (fun y : G => y*k) := fun _ _ e => mul_right_cancel e
  apply Law.ext'
  intro f
  rw [Law.ex_map,ex_unifOn,ex_unifOn,sum_image inj.injOn,card_image_of_injective _ inj]

theorem draws (hx : x ∈ T.X) {E : Finset G} (sub : E ⊆ T.D)
    (many : s.ζ*exp (-(2*s.W))*T.D.card ≤ E.card) :
    ∃ A : Finset G, ∃ a : A.Nonempty, A ⊆ V.sets (3*T.r) ∧ (A.card:ℝ) = exp s.h ∧
      exp (-(s.ζ*s.n)) ≤ ((unifOn A a).prod (unifOn A a)).pr
        (fun p => Hit E x (p.1⁻¹*p.2)) := by
  classical
  obtain ⟨k,hk,best⟩ := T.pick hx sub many
  refine ⟨T.data.A.image (fun g => g*k),T.data.a.image _,?_,?_,?_⟩
  · intro y hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    exact T.translated hg hk
  · rw [card_image_of_injective _ (show Function.Injective (fun g : G => g*k)
      from fun _ _ e => mul_right_cancel e),T.a_card]
  · rw [← unif_shift,Law.map_prod_map,Law.pr_map]
    exact best

theorem conj_dom (T : Tests V s R) (hx : x ∈ V.sets 2) {g : G} (hg : g ∈ T.D) :
    g⁻¹*x ∈ V.sets R ∧ g⁻¹*x*g ∈ V.sets R := by
  have pm := V.diff T.rp (by norm_num : (0:ℝ) ≤ 2) hg hx
  exact ⟨V.mono (by linarith only [T.room,T.r_one] : T.r+2 ≤ R) pm,
    V.mono (by linarith only [T.room,T.r_one] : T.r+2+T.r ≤ R)
      (V.mul (by linarith only [T.r_one] : 0 ≤ T.r+2) T.rp pm hg)⟩

end BabaiDiameter.Testing.Tests
