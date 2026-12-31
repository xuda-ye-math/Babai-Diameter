import BabaiDiameter.LogLog.FrozenOrbitIterate

/-! One short nonidentity element with few conjugates under all the original
generators of a soluble group. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open scoped Classical

theorem common_orbit {G I : Type} [Group G] [Finite G] [Nontrivial G]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (T : Finset G) (adm : Admissible T) (Z R : ℕ) (large : 10^10 ≤ Z)
    (lo : 100 ≤ R) (slow : R^4000 ≤ Z) (size : Real.log (Nat.card G) ≤ (Z:ℝ))
    (A : G → Matrix I I ℂ) (chart : Blocks.Chart (wordBalls T) ((Z:ℝ)^300) Z A)
    (dim : Fintype.card I ≤ R)
    (gap : ∀ g ∈ (wordBalls T).sets ((Z:ℝ)^300*(Z:ℝ)^300), g ≠ 1 →
      (Fintype.card I:ℝ) ≤ (A g-1).frobeniusNorm^2)
    (t : ℕ) (d : t ≤ Z) (depth : (4:ℝ)^t ≤ (Z:ℝ)^10)
    (sol : Subgroup.derivedSeries G t = ⊥) :
    ∃ z ∈ Vtlean.NonVN.ball T ((Z:ℝ)^277), z ≠ 1 ∧
      Real.log ((T.image (fun g => g*z*g⁻¹)).card:ℝ) ≤ 64*(t:ℝ)*(Real.log R)^2 := by
  obtain ⟨l,geom⟩ := word_geometry adm
  have f : Frame T l Z R A := ⟨geom,adm,large,lo,slow,size,chart,dim,gap⟩
  obtain ⟨C,normal,ab,nt,control⟩ := last_term adm large size depth sol
  obtain ⟨p,B,inc,live,norm,ready⟩ := start geom adm large size d control
  have term : Layers.term (Subgroup.closure (diff T (fun _ => ()))) t ≤
      Subgroup.centralizer (B : Set G) := by
    rw [constant_labels adm,Layers.top,sol]
    exact bot_le
  obtain ⟨z,small,ne,bound⟩ :=
    f.iterate (fun _ => ()) Subgroup.le_normalizer_of_normal depth term ready
  rw [Fintype.card_unit,Nat.cast_one,Real.log_one,zero_add] at bound
  exact ⟨z,small,ne,bound⟩

end BabaiDiameter.LogLog.Frozen
