import BabaiDiameter.Lifts.Kernel

/-! Factoring a second projection by the image of the kernel of the first. -/
set_option autoImplicit false
namespace BabaiDiameter.Lifts
open Subgroup Real Layers
open scoped commutatorElement
variable {G H P L : Type*} [Group G] [Group H] [Group P] [Group L]

theorem factor {p : H →* P} {r : H →* L} (a : Function.Surjective p)
    (b : Function.Surjective r) {l : ℕ} (k : Layers.term p.ker l = ⊥) :
    ∃ N : Subgroup L, ∃ _ : N.Normal, Layers.term N l = ⊥ ∧
      ∃ β : P →* L ⧸ N, Function.Surjective β ∧
        ∀ h, β (p h) = QuotientGroup.mk' N (r h) := by
  let N := p.ker.map r
  have n : N.Normal := Normal.map inferInstance r b
  let f := (QuotientGroup.mk' N).comp r
  have sub : p.ker ≤ f.ker := by
    intro h hh
    apply MonoidHom.mem_ker.mpr
    exact (QuotientGroup.eq_one_iff _).mpr (show r h ∈ N from ⟨h,hh,rfl⟩)
  let β := p.liftOfSurjective a ⟨f,sub⟩
  have e (h : H) : β (p h) = f h := by simp [β]
  refine ⟨N,n,?_,β,?_,e⟩
  · rw [show N = p.ker.map r from rfl,← Layers.map,k,Subgroup.map_bot]
  · intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨h,rfl⟩ := b y
    exact ⟨p h,e h⟩

theorem derived {p : H →* P} {r : H →* L} {N : Subgroup L} [N.Normal]
    (β : P →* L ⧸ N) (e : ∀ h, β (p h) = QuotientGroup.mk' N (r h))
    (B : Subgroup (L ⧸ N)) (l : ℕ) :
    (Layers.term ((B.comap β).comap p) l).map r ≤
      Layers.term (B.comap (QuotientGroup.mk' N)) l := by
  rw [Layers.map]
  apply Layers.mono
  rintro _ ⟨h,hh,rfl⟩
  rw [Subgroup.mem_comap,← e]
  exact hh

end BabaiDiameter.Lifts
