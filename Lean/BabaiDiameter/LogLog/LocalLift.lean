import BabaiDiameter.LogLog.LocalLiftImage
import BabaiDiameter.LogLog.LocalLiftCover

/-! Detection through local multiplication. The source has no global
order bound and the kernel hypothesis is restricted to the generated
subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Lifts Real Subgroup Vtlean.NonVN

namespace LocalLift

variable {G P L : Type*} [Group G] [Group P] [Group L] [Finite G] [Finite L]
  {S : Finset G} {ψ : G → L} {q : G →* P} {Y : ℝ} {l : ℕ}

theorem first_control (S : Finset G) (ψ : G → L) :
    (first S ψ).range ≤ Subgroup.closure (S : Set G) := by
  rw [← Subgroup.map_top,← generate S ψ,MonoidHom.map_closure]
  apply Subgroup.closure_mono
  rintro _ ⟨y,hy,rfl⟩
  exact (proj S ψ hy).1

theorem first_kernel
    (short : Layers.term (Subgroup.closure (S:Set G) ⊓ q.ker) l = ⊥) :
    Layers.term (q.comp (first S ψ)).ker l ≤ (first S ψ).ker := by
  rw [← Subgroup.map_eq_bot_iff,Layers.map]
  refine bot_unique ((Layers.mono ?_ l).trans short.le)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨first_control S ψ (show first S ψ x ∈ (first S ψ).range from ⟨x,rfl⟩),hx⟩

theorem graph_end (e : Exact S (Y^40) ψ) (a : ∀ z : P, ∃ x ∈ S, q x = z)
    (short : Layers.term (Subgroup.closure (S:Set G) ⊓ q.ker) l = ⊥)
    (size : log (Nat.card L) ≤ Y^10) (large : 100 ≤ Y) (cost : (4:ℝ)^l ≤ Y) :
    Layers.term (q.comp (first S ψ)).ker l = ⊥ := by
  classical
  let Γ := graph S ψ
  let r := (second S ψ).rangeRestrict
  let p := q.comp (first S ψ)
  let T := Lifts.letters S ψ
  let W := wordBalls T
  let A := T.image r
  have onto : Function.Surjective r := (second S ψ).rangeRestrict_surjective
  have gen : Subgroup.closure (A : Set (second S ψ).range) = ⊤ := by
    unfold A T
    rw [Finset.coe_image,← MonoidHom.map_closure,generate,Subgroup.map_top_of_surjective _ onto]
  have lifts : ∀ x ∈ A, ∃ y ∈ W.sets 1, r y = x := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hx
    exact ⟨y,subset_ball le_rfl hy,eq⟩
  have small : log (Nat.card (second S ψ).range) ≤ Y^11 :=
    (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
      (Nat.cast_le.mpr (second S ψ).range.card_le_card_group)).trans
      (size.trans (pow_le_pow_right₀ (by linarith) (by decide : 10 ≤ 11)))
  have source : Layers.Generating W T 1 (log (Nat.card Γ)) :=
    ⟨le_rfl,zero_le_one,subset_ball le_rfl,generate S ψ⟩
  have begin : Tracks W r p.ker (3*1) := start _ ((graph_lift ψ a).controlled source)
  have paths : Tracks W r (Layers.term p.ker l) (Y^40) :=
    (begin.derived (by norm_num) onto gen lifts small l).mono (Lifts.cost (by linarith) cost)
  have below : Layers.term p.ker l ≤ (first S ψ).ker := first_kernel short
  have zero : Layers.term p.ker l ≤ r.ker := by
    rw [← Subgroup.map_eq_bot_iff,← paths]
    apply bot_unique
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,hx,inK,rfl⟩
    have one := e.locality _ hx (MonoidHom.mem_ker.mp (below inK))
    exact mem_bot.mpr (by rw [one,map_one])
  apply bot_unique
  intro x hx
  have z : r x = 1 := MonoidHom.mem_ker.mp (zero hx)
  exact mem_bot.mpr (Lifts.injective S ψ x (MonoidHom.mem_ker.mp (below hx))
    (congrArg Subtype.val z))

end LocalLift

theorem local_detect {G P L : Type*} [Group G] [Group P] [Group L]
    [Finite G] [Finite P] [Finite L] {S : Finset G} {ψ : G → L} {q : G →* P}
    {Y : ℝ} {l : ℕ} (e : Exact S (Y^40) ψ) (a : ∀ z : P, ∃ x ∈ S, q x = z)
    (short : Layers.term (Subgroup.closure (S:Set G) ⊓ q.ker) l = ⊥)
    (size : log (Nat.card L) ≤ Y^10) (large : 100 ≤ Y) (cost : (4:ℝ)^l ≤ Y) :
    ∃ N : Subgroup (second S ψ).range, ∃ _ : N.Normal,
      ∃ β : P →* (second S ψ).range ⧸ N, Detected S ψ q l N β := by
  obtain ⟨N,n,k,β,b,eq⟩ := Lifts.factor (graph_lift ψ a).onto
    (second S ψ).rangeRestrict_surjective (LocalLift.graph_end e a short size large cost)
  exact ⟨N,n,β,k,b,eq⟩

end BabaiDiameter.LogLog
