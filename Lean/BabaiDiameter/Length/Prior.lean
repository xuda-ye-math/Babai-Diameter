import BabaiDiameter.Length.Fit
import BabaiDiameter.Length.Estimates

/-! A universe-independent induction hypothesis for smaller soluble groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Length
open Real Layers Subgroup
variable {G H : Type*} [Group G] [Group H] {x : ℝ} {n : ℕ}

def Prior (x : ℝ) : Prop :=
  ∀ (A : Type) [Group A] [Finite A] [Group.IsSolvable A], log (Nat.card A) < x →
    Subgroup.derivedSeries A (total (log (Nat.card A))) = ⊥

theorem Prior.apply (p : Prior x) (G : Type*) [Group G] [Finite G] [Group.IsSolvable G]
    (lt : log (Nat.card G) < x) :
    Subgroup.derivedSeries G (total (log (Nat.card G))) = ⊥ := by
  let : Fintype G := Fintype.ofFinite _
  obtain ⟨A,⟨f⟩⟩ : ∃ A : Type, Nonempty (A ≃ G) := ⟨_,⟨(Fintype.equivFin G).symm⟩⟩
  let : Finite A := Finite.of_injective f f.injective
  let : Group A := f.group
  let e : A ≃* G := f.mulEquiv
  let : Group.IsSolvable A :=
    Group.isSolvable_of_isSolvable_injective (f:=e.toMonoidHom) e.injective
  have sz := Nat.card_congr e.toEquiv
  have low := p A (by rw [sz]; exact lt)
  rw [sz] at low
  rw [← Subgroup.map_derivedSeries_eq (f:=e.toMonoidHom) e.surjective,low,Subgroup.map_bot]

theorem two (h : 2 ≤ n) : 1/2 ≤ log n := by
  exact Vtlean.NonVN.half_le_log_two.trans (log_le_log (by norm_num) (by exact_mod_cast h))

theorem later {m : ℕ} (endAt : Subgroup.derivedSeries G n = ⊥) (le : n ≤ m) :
    Subgroup.derivedSeries G m = ⊥ :=
  bot_unique ((Subgroup.derivedSeries_antitone G le).trans endAt.le)


end BabaiDiameter.Length
