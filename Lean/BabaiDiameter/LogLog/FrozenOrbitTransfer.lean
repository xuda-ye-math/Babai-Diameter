import BabaiDiameter.LogLog.FrozenOrbitTests
import BabaiDiameter.LogLog.FrozenOrbitSpan
import BabaiDiameter.LogLog.FrozenOrbitStart

/-! Transfer the short generators and the common profile to the orbit
subgroup without allowing the generator lengths to accumulate. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real
open scoped Classical

variable {G I : Type} [Group G] {T : Finset G} {Z R t j m : ℕ}
  {C B H : Subgroup G} {l : G → ℝ}
variable [C.Normal] {p : Profile C l Z} {inc : B ≤ C}

theorem Profile.Selected.propagate {y : Additive B} (sel : p.Selected inc j y)
    (geom : Geometry (wordBalls T) l) (large : 10^10 ≤ Z)
    (cost : l y.toMul.val ≤ (Z:ℝ)^276) {K : Subgroup G} (sub : K ≤ B)
    {X : Set (Additive K)} (gen : AddSubgroup.closure X = ⊤)
    (short : ∀ x ∈ X, ∃ g, l g ≤ 4*(Z:ℝ) ∧ x.toMul.val = g⁻¹*y.toMul.val*g) :
    p.Ready (sub.trans inc) j := by
  rcases sel with all | ⟨sep,tiny⟩
  · exact .inl (fun x => all (Additive.ofMul (Subgroup.inclusion sub x.toMul)))
  refine .inr ⟨sep,X,gen,?_,?_⟩
  · intro x hx
    obtain ⟨g,hg,eq⟩ := short x hx
    rw [eq]
    exact (geom.conj _ _).trans ((add_le_add cost (mul_le_mul_of_nonneg_left hg
      (by norm_num))).trans (generator_cost large))
  · intro x hx
    obtain ⟨g,hg,eq⟩ := short x hx
    apply tiny.after (sub.trans inc) geom _ eq
    rw [add_comm]
    exact add_le_add le_rfl (hg.trans (outer_reach large))

theorem Profile.Selected.descend [Finite G] {y : Additive B} (sel : p.Selected inc j y)
    (geom : Geometry (wordBalls T) l) (large : 10^10 ≤ Z) (size : log (Nat.card G) ≤ (Z:ℝ))
    (ne : y ≠ 0) (cost : l y.toMul.val ≤ (Z:ℝ)^276)
    {D : Set G} (eq : H = Subgroup.closure D) (small : ∀ x ∈ D, x ∈ ball T 2)
    (norm : H ≤ Subgroup.normalizer (B : Set G))
    (term : Layers.term H j ≤ Subgroup.centralizer {y.toMul.val}) :
    ∃ (K : Subgroup G) (le : K ≤ C), Nontrivial K ∧ H ≤ Subgroup.normalizer (K : Set G) ∧
      Layers.term H j ≤ Subgroup.centralizer (K : Set G) ∧ p.Ready le j := by
  obtain ⟨K,sub,nt,normal,trivial,X,gen,short⟩ :=
    orbit_span size geom eq small norm y.toMul.property ((add_ne_iff y).mp ne) term
  exact ⟨K,sub.trans inc,nt,normal,trivial,sel.propagate geom large cost sub gen short⟩

end BabaiDiameter.LogLog.Frozen
