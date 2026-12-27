import BabaiDiameter.InnerKernel.Identify
import BabaiDiameter.Sections.Perfect

/-! A perfect normal subgroup still mapping onto all inner automorphisms. -/
set_option autoImplicit false
namespace BabaiDiameter.InnerKernel
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}
variable {T : ι → Type*} [∀ i, Group (T i)] {i j k : ι}
  {q : G →* MulAut (∀ i, T i)} {u v : ∀ i, T i} {f g : MulAut (∀ i, T i)}
open FactorAction Retention
variable {δ : G →* MulAut H}
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]

theorem perfect_image [Group.IsPerfect H] : ⁅inn H,inn H⁆ = inn H := by
  have e : (⊤ : Subgroup H).map MulAut.conj = inn H := Subgroup.map_top _
  rw [← e,← map_commutator,← _root_.commutator_def,Group.IsPerfect.commutator_eq_top]

theorem residual [Finite G] [Group.IsPerfect H] (h : inn H ≤ δ.range) :
    ∃ P : Subgroup G, P.Normal ∧ ⁅P,P⁆ = P ∧ P ≤ inner δ ∧ inn H ≤ P.map δ := by
  let L := {B : Subgroup G | B.Normal ∧ B ≤ inner δ ∧ inn H ≤ B.map δ}
  have first : inner δ ∈ L := by
    refine ⟨inferInstance,le_rfl,?_⟩
    rw [FactorAction.inner,map_comap_eq]
    exact le_inf h le_rfl
  obtain ⟨P,m,a⟩ := (Set.toFinite L).exists_minimal ⟨_,first⟩
  obtain ⟨n,l,b⟩ := m
  have u : ⁅P,P⁆ ≤ P := Subgroup.commutator_le_self _
  have j : ⁅P,P⁆ ∈ L := by
    refine ⟨inferInstance,u.trans l,?_⟩
    rw [map_commutator]
    exact perfect_image.ge.trans (commutator_mono b b)
  exact ⟨P,n,u.antisymm (a j u),l,b⟩

theorem onto_inner {p : B →* H} (center : Subgroup.center H = ⊥)
    (e : ∀ x : B, MulAut.conj (p x) = δ x.val)
    (h : inn H ≤ B.map δ) : Function.Surjective p := by
  intro y
  obtain ⟨x,hx,d⟩ := h (show MulAut.conj y ∈ inn H from ⟨y,rfl⟩)
  exact ⟨⟨x,hx⟩,Coordinates.faithful center ((e _).trans d)⟩

theorem generate [Finite H] (center : Subgroup.center H = ⊥) (b : B ≤ inner δ)
    (h : inn H ≤ B.map δ) (c : Controlled V r B) :
    closure ((Coordinates.base V δ).sets r : Set H) = ⊤ := by
  obtain ⟨p,e⟩ := exists_lift center b
  have onto := onto_inner center e h
  obtain ⟨A,rfl,k⟩ := c
  apply top_unique
  rw [← map_top_of_surjective p onto,← Subgroup.closure_preimage_eq_top A,MonoidHom.map_closure]
  apply Subgroup.closure_mono
  rintro _ ⟨x,hx,rfl⟩
  exact Coordinates.mem.mpr ⟨x.val,k hx,Coordinates.inner_id.mpr (e x).symm⟩

end BabaiDiameter.InnerKernel
