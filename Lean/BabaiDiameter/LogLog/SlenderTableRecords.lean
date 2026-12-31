import BabaiDiameter.LogLog.SlenderTableTuple

/-! Use the commuting alphabet for conjugate lists and commutator arrays. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

namespace Slender

variable {G : Type} [Group G] {V : BallSystem G} {r v c : ℝ}

theorem conjugate_list (limit : Limit V (10*r) c) (rp : 2 ≤ r) (lo : 10 ≤ v)
    (A : Finset G) (len : A ⊆ V.sets (4*r))
    (comm : ∀ g ∈ V.sets (v/2), ∀ h ∈ V.sets (v/2), ∀ x ∈ A, ∀ y ∈ A,
      Commute (g*x*g⁻¹) (h*y*h⁻¹)) :
    log (((V.sets 2).image (fun g (a : A) => g⁻¹*(a:G)*g)).card:ℝ) ≤ A.card*c := by
  let D := (V.sets 2).biUnion fun g => A.image (fun a => g⁻¹*a*g)
  have sub : D ⊆ V.sets (10*r) := by
    intro x hx
    obtain ⟨g,hg,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    have h := V.conjugate (by norm_num : (0:ℝ) ≤ 2)
      (by linarith only [rp] : 0 ≤ 4*r) (V.inv hg) (len ha)
    rw [inv_inv] at h
    exact V.mono (by linarith only [rp] : 2*2+4*r ≤ 10*r) h
  have cm : ∀ a ∈ D, ∀ b ∈ D, Commute a b := by
    have e : 2 ≤ v/2 := by linarith only [lo]
    intro x hx y hy
    obtain ⟨g,hg,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h,hh,hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    simpa only [inv_inv] using comm _ (V.mono e (V.inv hg)) _ (V.mono e (V.inv hh))
      a ha b hb
  have h := limit.count (by linarith only [rp]) (V.sets 2) ⟨1,V.one (by norm_num)⟩
    (fun g (a : A) => g⁻¹*(a:G)*g) id Function.injective_id D sub cm
    (fun g hg a => Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_image_of_mem _ a.property⟩)
  rw [Fintype.card_coe] at h
  exact h

theorem array_list {A B : Type} [Fintype A] [Fintype B]
    (limit : Limit V (10*r) c) {T : ℝ} {Y : Finset G} {x : A → G} {z : B → G}
    {f : G → A → B → G} (table : Spectral.Table V T r Y x z f) (ne : Y.Nonempty) :
    log ((Y.image f).card:ℝ) ≤ (Fintype.card A:ℝ)*Fintype.card B*c := by
  have sub := table.short.trans (V.mono (by linarith only [table.rp] : 8*r ≤ 10*r))
  have h := limit.count (by linarith only [table.rp]) Y ne f Function.uncurry
    Function.uncurry_injective _ sub table.comm
    (fun y hy p => Spectral.entry hy p.1 p.2)
  rw [Fintype.card_prod,Nat.cast_mul] at h
  exact h

end Slender
end BabaiDiameter.LogLog.Packing
