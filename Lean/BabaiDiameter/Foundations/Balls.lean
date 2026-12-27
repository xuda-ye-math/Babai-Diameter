import BabaiDiameter.Foundations.Displacement

/-! Increasing balls and the comparison between word length and displacement. -/
set_option autoImplicit false
namespace BabaiDiameter
open Vtlean.NonVN Matrix
open scoped commutatorElement
universe u v
variable {G : Type u} [Group G]

/-- A value at zero is included to handle empty words. No generation is imposed. -/
structure BallSystem (G : Type u) [Group G] where
  sets : ℝ → Finset G
  one : ∀ {r}, 0 ≤ r → 1 ∈ sets r
  inv : ∀ {r} {g : G}, g ∈ sets r → g⁻¹ ∈ sets r
  mono : ∀ {r t}, r ≤ t → sets r ⊆ sets t
  mul : ∀ {r t} {g h : G}, 0 ≤ r → 0 ≤ t → g ∈ sets r → h ∈ sets t → g * h ∈ sets (r+t)

namespace BallSystem
variable (V : BallSystem G) {r t u : ℝ} {g h : G} {A : Finset G}

theorem inv_iff : g⁻¹ ∈ V.sets r ↔ g ∈ V.sets r :=
  ⟨fun hg => inv_inv g ▸ V.inv hg, V.inv⟩

theorem positive (hr : 0 ≤ r) : 0 < (V.sets r).card :=
  Finset.card_pos.mpr ⟨1, V.one hr⟩

theorem diff (hr : 0 ≤ r) (ht : 0 ≤ t) (hg : g ∈ V.sets r) (hh : h ∈ V.sets t) :
    g⁻¹ * h ∈ V.sets (r+t) := V.mul hr ht (V.inv hg) hh

theorem conjugate (hr : 0 ≤ r) (ht : 0 ≤ t) (hg : g ∈ V.sets r) (hh : h ∈ V.sets t) :
    g * h * g⁻¹ ∈ V.sets (2*r+t) :=
  V.mono (by linarith : r+t+r ≤ 2*r+t) (V.mul (add_nonneg hr ht) hr (V.mul hr ht hg hh) (V.inv hg))

theorem commutator (hr : 0 ≤ r) (ht : 0 ≤ t) (hg : g ∈ V.sets r) (hh : h ∈ V.sets t) :
    ⁅g,h⁆ ∈ V.sets (2*r+2*t) := by
  rw [commutatorElement_def]
  exact V.mono (by linarith : 2*r+t+t ≤ 2*r+2*t)
    (V.mul (by positivity : 0 ≤ 2*r+t) ht (V.conjugate hr ht hg hh) (V.inv hh))

theorem product (hr : 0 ≤ r) (w : List G) (hw : ∀ x ∈ w, x ∈ V.sets r) :
    w.prod ∈ V.sets (w.length * r) := by
  induction w with
  | nil => simpa using V.one (le_refl 0)
  | cons x w ih =>
    rw [List.forall_mem_cons] at hw
    rw [List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact V.mul hr (by positivity) hw.1 (ih hw.2)

theorem words (hr : 0 ≤ r) (ht : 0 ≤ t) (ha : A ⊆ V.sets r) :
    ball A t ⊆ V.sets (t*r) := by
  intro g hg
  obtain ⟨w, letters, len, rfl⟩ := (mem_ball_iff ht).mp hg
  refine V.mono (mul_le_mul_of_nonneg_right len hr) (V.product hr w ?_)
  intro s hs
  exact (letters s hs).elim (fun a => ha a) (fun a => (V.inv_iff).mp (ha a))

theorem admissible (hr : 0 ≤ r) (ha : A ⊆ V.sets r) (gen : Subgroup.closure (A : Set G) = ⊤) :
    Admissible (V.sets r) :=
  ⟨V.one hr, fun _ hx => V.inv hx,
    top_unique (gen ▸ Subgroup.closure_mono (Finset.coe_subset.mpr ha))⟩

/-- Restrict the balls to an arbitrary subgroup. -/
noncomputable def restrict (H : Subgroup G) [Fintype H] : BallSystem H := by
  classical
  let U := fun r => Finset.univ.filter (fun g : H => g.val ∈ V.sets r)
  have mem {g : H} {r : ℝ} : g ∈ U r ↔ g.val ∈ V.sets r := by simp [U]
  exact ⟨U, fun hr => mem.mpr (V.one hr), fun hg => mem.mpr (V.inv (mem.mp hg)),
    fun hrs _ hg => mem.mpr (V.mono hrs (mem.mp hg)),
    fun hr ht hg hh => mem.mpr (V.mul hr ht (mem.mp hg) (mem.mp hh))⟩

theorem mem_restrict {H : Subgroup G} [Fintype H] {x : H} :
    x ∈ (V.restrict H).sets r ↔ x.val ∈ V.sets r := by
  classical simp [restrict]

end BallSystem

noncomputable def wordBalls (S : Finset G) : BallSystem G where
  sets := ball S
  one := fun _ => one_ball _ _
  inv := mem_ball_inv
  mono := ball_mono
  mul := mem_ball_mul

variable [Fintype G]
noncomputable def displacementBalls (v : G → ℝ) : BallSystem G where
  sets := dispBall v
  one := fun hr => mem_dispBall.mpr (by simpa [displacement, l2Norm_def] using hr)
  inv := fun h => mem_dispBall.mpr (by rw [displacement_inv]; exact mem_dispBall.mp h)
  mono := fun le _ h => mem_dispBall.mpr ((mem_dispBall.mp h).trans le)
  mul := fun _ _ hg hh => mem_dispBall.mpr
    ((displacement_mul v _ _).trans (add_le_add (mem_dispBall.mp hg) (mem_dispBall.mp hh)))

theorem word_subset_disp {v : G → ℝ} {A : Finset G} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : A ⊆ dispBall v s) :
    ball A t ⊆ dispBall v (t*s) := (displacementBalls v).words hs ht ha

end BabaiDiameter
