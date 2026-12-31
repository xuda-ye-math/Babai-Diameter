import BabaiDiameter.LogLog.WindowEntry

/-! The final witness in a commutator segment has a strictly smaller
minimum. A failure of this inequality produces a forbidden run. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Window
open Matrix Real Vtlean.NonVN
open scoped commutatorElement
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r : ℕ}
variable {U q : ℕ} {v₀ : G → ℝ}

namespace Entry
variable {s : Setup k X U S v₀} (a : Entry s q)

abbrev amount := energy a.v (referenceLaw s.reg a.adm) a.x (ceiling U X q) 0

theorem size : (a.A.card:ℝ) ≤ 20*X := by
  linarith only [a.small,show (q:ℝ) ≤ U from Nat.cast_le.mpr a.t,s.room,s.reg.positive]

theorem close : l2Norm (a.v-v₀) ≤ 1/8 :=
  a.near.trans (budget s.reg s.pay a.t).2.2.2.1

theorem norm : 1/2 ≤ l2Norm a.v ∧ l2Norm a.v ≤ 3/2 := by
  have u := l2Norm_add_le (a.v-v₀) v₀
  have v := l2Norm_sub_le a.v (a.v-v₀)
  rw [sub_add_cancel,s.unit] at u
  rw [sub_sub_cancel,s.unit] at v
  constructor <;> linarith only [u,v,a.close]

variable [Nontrivial G]

theorem lower : exp (-3*(U:ℝ)) ≤ a.amount :=
  floor s.reg s.large s.le s.adm s.vol a.adm a.short a.size s.escape s.detect
    (by rw [add_zero]; linarith only [a.close]) (ball_mono (start_fits s.reg) a.word)
    a.ne (ceiling_bounds s.reg s.room a.t).1

set_option maxRecDepth 8192
theorem drop :
    ∃ y ∈ ball a.A (radiusScale k X ^ 2), y ≠ 1 ∧
      (∀ E, (regularAction G).AdmissibleProjection (S ∪ a.A) (radiusScale k X) (bound k X S) E →
        (regularAction G).motion E y ≤ 2 / radiusScale k X) ∧
      singleEnergy a.v (referenceLaw s.reg a.adm) y (reserve U X q) (2/X) ≤
        a.amount / radiusScale k X ^ 1000 := by
  have mv := moves s.reg s.large s.le s.adm s.vol a.adm a.short s.central
  obtain ⟨f,g,ini,step,spec⟩ := witness_segment s.reg a.adm mv (S ∪ a.A)
    Finset.subset_union_right _ a.word a.ne a.init
  obtain ⟨word,nt,test⟩ := spec _ le_rfl
  refine ⟨_,word,nt,test,?_⟩
  by_contra! stable
  have off : 0 ≤ reserve U X q ∧ reserve U X q ≤ X^7 :=
    (reserve_bounds s.reg s.room a.t).imp_left (le_trans (pow_nonneg s.reg.positive.le 6))
  obtain ⟨lo,hi,range⟩ := prices s.reg s.room a.lower a.high
  have base : energy a.v (referenceLaw s.reg a.adm) (f 0) (reserve U X q+X^5) 0 =
      a.amount := by rw [ini]; rfl
  have trial : Run k X S a.v (reserve U X q) a.A (bound k X S) :=
    ⟨s.reg,s.integral,off,a.norm.1,by linarith only [a.norm.2],a.adm,a.size,a.cover,
     a.short,s.volA a.short,s.ambient,a.mean.trans (budget s.reg s.pay a.t).2.2.1,
     rankThreshold_lower _ _,s.maxrank,f,g,fun {i} => step i,fun {i} => spec i,
     _,_,lo,hi,range,fun {_ _} => segment_bounds s.reg a.adm a.size f g step off base stable.le,
     s.no_endpoints a.short⟩
  exact trial.impossible s.tiny

end Entry
end BabaiDiameter.LogLog.Window
