import BabaiDiameter.Observe.Records

/-! Equal observations identify the input at every edge unmarked in both assignments. -/
set_option autoImplicit false
namespace BabaiDiameter.Observe
open Incidence Incidence.Port Mixing Module Submodule Natural Flags
variable {b : ℕ} {H G K V : Type*} [Group H] [Group G] [Field K] [AddCommGroup V] [Module K V]

variable {ρ : H →* (V ≃ₗ[K] V)} {p : H →* G}
  {g : FieldAt b H} {Y Z : Edge b → H} {j : ℕ}

theorem recovery [FiniteDimensional K V] (irr : OrbitSize.Irreducible ρ) (inj : Function.Injective ρ)
    (center : p.ker ≤ Subgroup.center H) (pos : 0 < (finrank K V:ℝ))
    (sy : ∀ e, Tiny ρ (Y e)) (sz : ∀ e, Tiny ρ (Z e)) (eq : record p g Y = record p g Z)
    (budget : j+j ≤ b+1) (e : Edge b) (l : ¬ Mark ρ g Y j e) (r : ¬ Mark ρ g Z j e) :
    Y e = Z e := by
  have a : testL ρ g Y j e = ⊥ := Classical.byContradiction fun no => l (Or.inl no)
  have d : testR ρ g Z j e = ⊥ := Classical.byContradiction fun no => r (Or.inr no)
  have c (v : Vertex b) (i : Port) :
      Fits (diff ρ (Y (edge v i)) (Z (edge v i))) (columns ρ Y v i) (rows ρ Z v i) :=
    constrained ρ _ _
  have h := (equation irr inj center pos sy sz eq).recover c budget
    (v:=source e) (i:=e.2) a d
  rw [at_source] at h
  exact diff_eq ρ inj h

theorem short_record {B : BallSystem G} {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (letters : ∀ e, p (Y e) ∈ B.sets s) (walk : ∀ v i, p (g v i) ∈ B.sets t)
    (v : Vertex b) : record p g Y v ∈ B.sets (3*s+6*t) := by
  have a (i : Port) : p (letter (labels Y v) (g v) i) ∈ B.sets (2*t+s) := by
    rw [letter,map_mul,map_mul,map_inv]
    exact B.conjugate ht hs (walk _ _) (letters _)
  rw [record,product,map_mul,map_mul]
  exact B.mono (by linarith : 2*t+s+(2*t+s)+(2*t+s) ≤ 3*s+6*t)
    (B.mul (by positivity) (by positivity) (B.mul (by positivity) (by positivity) (a _) (a _)) (a _))


end BabaiDiameter.Observe
