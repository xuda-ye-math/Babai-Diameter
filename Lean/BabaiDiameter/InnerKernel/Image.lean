import BabaiDiameter.FactorAction.Reduction
import BabaiDiameter.Coordinates.Diameter

/-! Ball systems on arbitrary quotients and lifts from diameter bounds. -/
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

open scoped Classical

noncomputable def image (V : BallSystem G) (f : G →* H) : BallSystem H where
  sets r := (V.sets r).image f
  one h := Finset.mem_image.mpr ⟨1,V.one h,map_one _⟩
  inv := by
    intro r x hx
    obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_,V.inv m,map_inv _ _⟩
  mono h := Finset.image_mono _ (V.mono h)
  mul := by
    intro r t x y a b hx hy
    obtain ⟨u,m,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,n,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_,V.mul a b m n,map_mul _ _ _⟩

theorem mem_image {f : G →* H} {x : H} :
    x ∈ (image V f).sets r ↔ ∃ y ∈ V.sets r, f y = x := Finset.mem_image

theorem image_gen {f : G →* H} (g : Generating V S s X) (e : Function.Surjective f) :
    closure ((image V f).sets s : Set H) = ⊤ := by
  apply top_unique
  rw [← map_top_of_surjective f e,← g.gen,MonoidHom.map_closure]
  apply Subgroup.closure_mono
  rintro _ ⟨x,hx,rfl⟩
  exact mem_image.mpr ⟨_,g.short hx,rfl⟩

theorem image_lift (g : Generating V S s X) {f : G →* H} (e : Function.Surjective f)
    (tn : 0 ≤ t) (bound : ∀ A : Finset H, closure (A : Set H) = ⊤ →
      ∀ x, x ∈ Vtlean.NonVN.ball A t) : Lifts.Lift V (t*s) f := by
  intro x
  have a := bound _ (image_gen g e) x
  exact mem_image.mp ((image V f).words g.pos tn (Finset.Subset.refl _) a)

end BabaiDiameter.InnerKernel
