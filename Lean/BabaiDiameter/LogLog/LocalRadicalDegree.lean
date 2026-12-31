import BabaiDiameter.LogLog.LocalRadicalTable

/-! An individual factor is detected in the block action, the column
action, or the corrected representation of the remaining central cover. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Subgroup Sections Detection Blocks

namespace LocalVisible
variable {G I : Type} [Group G] [Finite G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {M : G → Matrix I I ℂ} {s Y : ℝ}
  {ι : Type} [Finite ι] {T : ι → Type} [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] {q : G →* (∀ i, T i)}

omit [∀ i, Finite (T i)] in
theorem central_factor_degree (na : ∀ i, ¬ IsMulCommutative (T i))
    (h : Chart V s Y M) {R : Set ι} {W : Subgroup G}
    (c : Cover V q (block T R) (s*Y^26) W) {i : ι} (hi : i ∈ R) :
    Degree (T i) (2*Fintype.card I^2) := by
  have : Nonempty I := h.model.dimension
  obtain ⟨p,onto,sub⟩ := Weighted.central_projection na c hi
  obtain ⟨ρ,inj,_⟩ := h.faithful W (fun _ t => h.mono (c.short _ t) (by decide))
  let A := Summands.internal q W i
  have ker : p.ker = Subgroup.center A := by
    refine le_antisymm sub ?_
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply Subgroup.mem_bot.mp
    rw [← Sections.centerless (na i)]
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨z,rfl⟩ := onto y
    rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hx z]
  exact (Sections.of_central p onto ker ((MonoidHom.ofClass ρ).comp A.subtype)
    (inj.comp A.subtype_injective)).mono (by omega)

theorem factor_degree (na : ∀ i, ¬ IsMulCommutative (T i))
    (h : Chart V s Y M) (vol : log ((V.sets (s*Y^50)).card:ℝ) ≤ Y)
    (gen : Subgroup.closure (V.sets s : Set G) = ⊤) (onto : ∀ z, ∃ x ∈ V.sets s, q x = z)
    {m : ℕ} (endAt : Layers.term q.ker m = ⊥) (cost : (4:ℝ)^m ≤ Y) (i : ι) :
    Degree (T i) (2*Fintype.card I^2) := by
  have small := image_volume (Finset.Subset.refl _) onto h.start h.one vol
  obtain ⟨D,n,_,two,ctl,capt⟩ := capture q h.start (by linarith only [h.large]) vol gen endAt cost
  obtain ⟨Z,z,J,d,e,σ,χ,u⟩ := Columns.setting h D two
  let : Fintype J := Fintype.ofSurjective e u.onto
  obtain ⟨E,R,w⟩ := u.common
  obtain ⟨A,B,L₁,L₂,v,t,W,c⟩ :=
    three na u small cost w vol ctl capt endAt (Finset.Subset.refl _) onto
  by_cases ha : i ∈ A
  · by_cases hb : (⟨i,ha⟩ : A) ∈ B
    · exact central_factor_degree na h c (show i ∈ nested B from ⟨⟨i,ha⟩,hb,rfl⟩)
    · let j : (Bᶜ : Set A) := ⟨⟨i,ha⟩,hb⟩
      obtain ⟨p,f,_,_⟩ := t.data
      let a := Pi.evalMonoidHom (fun k : (Bᶜ : Set A) => T k.val.val) j
      have sur : Function.Surjective a := Function.surjective_eval j
      exact Columns.small_degree u w.small (a.comp p) (sur.comp f)
  · let j : (Aᶜ : Set ι) := ⟨i,ha⟩
    obtain ⟨p,f,_,_⟩ := v.data
    let a := Pi.evalMonoidHom (fun k : (Aᶜ : Set ι) => T k.val) j
    have sur : Function.Surjective a := Function.surjective_eval j
    apply (Sections.of_permutation J (a.comp p) (sur.comp f)).mono
    rw [Nat.card_eq_fintype_card]
    exact (Detection.card u).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by decide)))

end LocalVisible
end BabaiDiameter.LogLog
