import BabaiDiameter.Columns.Automorphism

/-! Every prefix of a short word fixed on letters stays in the permutation kernel. -/
set_option autoImplicit false
namespace BabaiDiameter.Columns
open Phases Blocks Subgroup
open scoped commutatorElement
variable {I J G H : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]

open Vtlean.NonVN
variable {S : Finset G} {r : ℝ}

omit [DecidableEq J] in
theorem word_kernel (p : Lifts.Exact S r π) (id : ∀ x ∈ S, π x = 1) (hx : x ∈ ball S r) :
    π x = 1 := by
  have nn := zero_le_one.trans p.radius
  obtain ⟨w,hw,le,rfl⟩ := (mem_ball_iff nn).mp hx
  induction w with
  | nil => exact p.one
  | cons x w ih =>
    rw [List.forall_mem_cons] at hw
    rw [List.length_cons,Nat.cast_succ] at le
    have wl : (w.length:ℝ) ≤ r := by linarith
    have mem : w.prod ∈ ball S r := (mem_ball_iff nn).mpr ⟨w,hw.2,wl,rfl⟩
    have k : x ∈ ball S r ∧ π x = 1 := by
      rcases hw.1 with a|a
      · exact ⟨subset_ball p.radius a,id x a⟩
      · have m := subset_ball p.radius a
        have b := p.inv m
        rw [inv_inv,id _ a,inv_one] at b
        exact ⟨by simpa only [inv_inv] using mem_ball_inv m,b⟩
    rw [List.prod_cons] at hx ⊢
    rw [p.mul _ k.1 _ mem hx,k.2,ih hw.2 wl mem,one_mul]

namespace Setting
variable (h : Setting V s Y D M e π χ)
include h

theorem word_radius (sub : ∀ x ∈ S, Fixed V s Y π 10 x) (hx : x ∈ ball S (Y^40)) :
    Within V s Y 50 x := by
  have t : S ⊆ V.sets (s*Y^10) := fun x hx => (sub x hx).1
  have p := h.chart.Ypos
  apply V.mono _ (V.words (h.chart.nn 10) (by positivity : 0 ≤ Y^40) t hx)
  exact le_of_eq (by ring)

theorem word_fixed (sub : ∀ x ∈ S, Fixed V s Y π 10 x) (hx : x ∈ ball S (Y^40)) :
    Fixed V s Y π 50 x := by
  have t := h.toSystem.toAction
  have b {z} (c : z ∈ ball S (Y^40)) :=
    h.chart.mono (h.word_radius sub c) (by decide : 50 ≤ 90)
  have m : Lifts.Exact S (Y^40) π :=
    ⟨one_le_pow₀ h.chart.one,t.identity,fun _ p _ q r => t.mul (b p) (b q) (b r)⟩
  exact ⟨h.word_radius sub hx,word_kernel m (fun _ k => (sub _ k).2) hx⟩

end Setting

theorem Common.exactOn (w : Common V s Y D χ T R) (h : Setting V s Y D M e π χ)
    (sub : ∀ x ∈ S, Fixed V s Y π 10 x) : Lifts.Exact S (Y^40) (w.action h) :=
  ⟨one_le_pow₀ h.chart.one,w.identity h,fun _ p _ q r =>
    w.multiply h (h.word_fixed sub p) (h.word_fixed sub q) (h.word_fixed sub r)⟩

end BabaiDiameter.Columns
