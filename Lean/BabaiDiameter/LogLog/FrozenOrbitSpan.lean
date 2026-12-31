import BabaiDiameter.LogLog.FrozenOrbitStable

/-! A derived term centralizing one element centralizes its full orbit.
A bounded set of conjugates generates the new invariant subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real
open scoped Classical

variable {G I : Type} [Group G] {T : Finset G} {Z R t j m : ℕ}
  {C B H : Subgroup G} {l : G → ℝ}

theorem term_conjugate {x g : G} (hx : x ∈ Layers.term H j) (hg : g ∈ H) :
    g*x*g⁻¹ ∈ Layers.term H j := by
  rw [← Layers.inside] at hx ⊢
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨_,Subgroup.Normal.conj_mem _ hy (⟨g,hg⟩ : H),rfl⟩

theorem translates_central {z : G} {i : ℕ}
    (term : Layers.term H j ≤ Subgroup.centralizer {z}) :
    Layers.term H j ≤ Subgroup.centralizer ((Subgroup.closure (translates T H z i)) : Set G) := by
  rw [Subgroup.centralizer_closure]
  intro x hx
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨g,hg,_,rfl⟩
  have e := Subgroup.mem_centralizer_iff.mp (term (term_conjugate hx hg)) z (Set.mem_singleton _)
  calc
    (g⁻¹*z*g)*x = g⁻¹*(z*(g*x*g⁻¹))*g := by simp [mul_assoc]
    _ = g⁻¹*((g*x*g⁻¹)*z)*g := by rw [e]
    _ = x*(g⁻¹*z*g) := by simp [mul_assoc]

theorem orbit_span [Finite G] (size : log (Nat.card G) ≤ (Z:ℝ))
    (geom : Geometry (wordBalls T) l) {D : Set G} (eq : H = Subgroup.closure D)
    (small : ∀ x ∈ D, x ∈ ball T 2) (norm : H ≤ Subgroup.normalizer (B : Set G))
    {z : G} (hz : z ∈ B) (ne : z ≠ 1)
    (term : Layers.term H j ≤ Subgroup.centralizer {z}) :
    ∃ K : Subgroup G, K ≤ B ∧ Nontrivial K ∧ H ≤ Subgroup.normalizer (K : Set G) ∧
      Layers.term H j ≤ Subgroup.centralizer (K : Set G) ∧
      ∃ X : Set (Additive K), AddSubgroup.closure X = ⊤ ∧
        ∀ x ∈ X, ∃ g, l g ≤ 4*(Z:ℝ) ∧ x.toMul.val = g⁻¹*z*g := by
  obtain ⟨i,le,stable⟩ := orbit_plateau size (translates_mono (T:=T) (H:=H) (z:=z))
  let K := Subgroup.closure (translates T H z i)
  refine ⟨K,?_,K.nontrivial_iff_ne_bot.mpr ?_,translates_normal eq small stable,
    translates_central term,?_⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g,hg,_,rfl⟩
    exact (Subgroup.mem_normalizer_iff''.mp (norm hg) z).mp hz
  · intro bot
    have mem : z ∈ K := Subgroup.subset_closure (show z ∈ translates T H z i from
      ⟨1,H.one_mem,one_ball _ _,by simp⟩)
    rw [bot] at mem
    exact ne (Subgroup.mem_bot.mp mem)
  · obtain ⟨X,gen,mem⟩ := additive_generators (show Subgroup.closure (translates T H z i) = K from rfl)
    refine ⟨X,gen,?_⟩
    intro x hx
    obtain ⟨g,_,cost,e⟩ := mem x hx
    have hi : (i:ℝ) ≤ 2*(Z:ℝ) := by exact_mod_cast le
    exact ⟨g,((geom.mem g (2*(i:ℝ)) (by positivity)).mp cost).trans (by linarith only [hi]),e.symm⟩

end BabaiDiameter.LogLog.Frozen
