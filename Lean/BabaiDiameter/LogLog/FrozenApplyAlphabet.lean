import BabaiDiameter.LogLog.FrozenOrbitCommon

/-! Pass to the generated subgroup, using all words of length at most one
as admissible generators. This retains the original word metric. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Freezing
open Vtlean.NonVN Real
open scoped Classical

variable {G : Type} [Group G] {T : Finset G} {H : Subgroup G}

structure Alphabet (T : Finset G) (H : Subgroup G) (S : Finset H) : Prop where
  adm : Admissible S
  covers : ∀ x ∈ T, ∃ y ∈ S, y.val = x
  project : ∀ r : ℝ, 0 ≤ r → ∀ y ∈ ball S r, y.val ∈ ball T r

theorem alphabet [Finite G] (T : Finset G) (eq : H = Subgroup.closure (T : Set G)) :
    ∃ S : Finset H, Alphabet T H S := by
  let _ := Fintype.ofFinite H
  let V := (wordBalls T).restrict H
  let S := V.sets 1
  have cover (x : G) (hx : x ∈ T) : ∃ y ∈ S, y.val = x := by
    have mem : x ∈ H := eq.ge (Subgroup.subset_closure hx)
    exact ⟨⟨x,mem⟩,(wordBalls T).mem_restrict.mpr (subset_ball le_rfl hx),rfl⟩
  have gen : Subgroup.closure (S : Set H) = ⊤ := by
    apply Subgroup.map_injective H.subtype_injective
    apply le_antisymm (Subgroup.map_mono le_top)
    rw [MonoidHom.map_closure,Subgroup.map_top,Subgroup.range_subtype]
    exact eq.le.trans (Subgroup.closure_mono fun x hx => cover x hx)
  refine ⟨S,V.admissible zero_le_one (Finset.Subset.refl _) gen,cover,?_⟩
  intro r hr y hy
  have len := V.words zero_le_one hr (Finset.Subset.refl S) hy
  rw [mul_one] at len
  exact (wordBalls T).mem_restrict.mp len

theorem live (nt : ∃ x ∈ T, x ≠ 1) (eq : H = Subgroup.closure (T : Set G)) :
    Nontrivial H := by
  apply H.nontrivial_iff_ne_bot.mpr
  intro bot
  obtain ⟨x,hx,ne⟩ := nt
  have mem : x ∈ H := eq.ge (Subgroup.subset_closure hx)
  exact ne (Subgroup.mem_bot.mp (by rwa [← bot]))

theorem Alphabet.count [dec : DecidableEq H] {S : Finset H} (a : Alphabet T H S)
    (nt : ∃ x ∈ T, x ≠ 1) (z : H) :
    log ((T.image (fun g => g*z.val*g⁻¹)).card:ℝ) ≤
      log ((S.image (fun g => g*z*g⁻¹)).card:ℝ) := by
  have sub : T.image (fun g => g*z.val*g⁻¹) ⊆ (S.image (fun g => g*z*g⁻¹)).image H.subtype := by
    intro y hy
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x,hx,rfl⟩ := a.covers g hg
    exact Finset.mem_image.mpr ⟨x*z*x⁻¹,Finset.mem_image.mpr ⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨x,hx,_⟩ := nt
  exact log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨_,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩))
    (Nat.cast_le.mpr ((Finset.card_le_card sub).trans Finset.card_image_le))

end BabaiDiameter.LogLog.Freezing
