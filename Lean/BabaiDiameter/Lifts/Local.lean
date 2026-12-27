import BabaiDiameter.Lifts.Graph

/-! Exact local multiplication identifies every short word in the graph. -/
set_option autoImplicit false
namespace BabaiDiameter.Lifts
open Subgroup Real Layers
open scoped commutatorElement
variable {G H P L : Type*} [Group G] [Group H] [Group P] [Group L]

open Vtlean.NonVN
variable {S : Finset G} {R t : ℝ} {ψ : G → L}

structure Exact (S : Finset G) (R : ℝ) (ψ : G → L) : Prop where
  radius : 1 ≤ R
  one : ψ 1 = 1
  mul : ∀ x ∈ ball S R, ∀ y ∈ ball S R, x*y ∈ ball S R → ψ (x*y) = ψ x * ψ y

theorem Exact.inv (a : Exact S R ψ) {x : G} (hx : x ∈ ball S R) :
    ψ x⁻¹ = (ψ x)⁻¹ := by
  have h := a.mul x hx x⁻¹ (mem_ball_inv hx) (by rw [mul_inv_cancel]; exact one_ball _ _)
  rw [mul_inv_cancel,a.one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

variable [Finite G] [Finite L]
theorem projects (p : 0 ≤ t) {z : graph S ψ} (hz : z ∈ ball (letters S ψ) t) :
    first S ψ z ∈ ball S t := by
  have h (x) (hx : x ∈ letters S ψ) : first S ψ x ∈ ball S 1 :=
    subset_ball le_rfl (proj _ _ hx).1
  simpa only [one_mul] using transport _ zero_le_one p h hz

theorem Exact.check (a : Exact S R ψ) {z : graph S ψ} (hz : z ∈ ball (letters S ψ) R) :
    ψ (first S ψ z) = second S ψ z := by
  have nn : 0 ≤ R := zero_le_one.trans a.radius
  obtain ⟨w,hw,le,rfl⟩ := (mem_ball_iff nn).mp hz
  induction w with
  | nil => simp only [List.prod_nil,map_one,a.one]
  | cons x w ih =>
    rw [List.forall_mem_cons] at hw
    rw [List.length_cons,Nat.cast_succ] at le
    have wle : (w.length:ℝ) ≤ R := by linarith
    have mem : w.prod ∈ ball (letters S ψ) R := (mem_ball_iff nn).mpr ⟨w,hw.2,wle,rfl⟩
    have base : first S ψ x ∈ ball S R ∧ ψ (first S ψ x) = second S ψ x := by
      rcases hw.1 with e | e
      · exact ⟨subset_ball a.radius (proj _ _ e).1,(proj _ _ e).2⟩
      · obtain ⟨k,t⟩ := proj _ _ e
        have m := subset_ball a.radius k
        have b := (a.inv m).trans (congrArg Inv.inv t)
        simp only [map_inv,inv_inv] at b
        exact ⟨by simpa only [map_inv,inv_inv] using mem_ball_inv m,b⟩
    have eq := ih hw.2 wle mem
    have both := projects nn hz
    rw [List.prod_cons,map_mul] at both
    rw [List.prod_cons,map_mul,map_mul,a.mul _ base.1 _ (projects nn mem) both,base.2,eq]

theorem Exact.locality (a : Exact S R ψ) :
    ∀ z ∈ (wordBalls (letters S ψ)).sets R, first S ψ z = 1 → z = 1 := by
  intro z hz e
  exact injective S ψ z e ((a.check hz).symm.trans (by rw [e,a.one]))

end BabaiDiameter.Lifts
