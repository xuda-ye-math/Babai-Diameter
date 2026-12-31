import BabaiDiameter.LogLog.WindowRenew

/-! A complete reset and the finite iteration. -/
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

variable [Nontrivial G]

include a
set_option maxRecDepth 8192

theorem successor (lt : q < U) : Nonempty (Entry s (q+1)) := by
  have xp := s.reg.positive
  have lo := (pow_le_pow_right₀ s.reg.xpos (by decide : 2 ≤ 6)).trans
    (reserve_bounds s.reg s.room a.t).1
  obtain ⟨y,word,nt,test,drop⟩ := a.drop
  obtain ⟨z,hz,eq⟩ := (single_energy_min a.v (referenceLaw s.reg a.adm) y
    ((sq_nonneg _).trans lo) (by positivity : 0 ≤ 2/X)).1
  obtain ⟨small,near⟩ := a.within hz
  have low := floor s.reg s.large s.le s.adm s.vol a.adm a.short a.size s.escape
    s.detect near word nt lo
  have low' := (exp_le_exp.mpr (by linarith only [s.le] : -3*X ≤ -3*(U:ℝ))).trans low
  obtain ⟨top,hi,dec⟩ := price_drop s.reg a.high a.decay (eq.le.trans drop)
  have mem := a.detect_letter near top
  have good := enlarged a.A y a.adm
  have inc : a.A ⊆ insert y (insert y⁻¹ a.A) :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have bill := budget s.reg s.pay a.t
  obtain ⟨bl,bu⟩ := ceiling_bounds s.reg s.room (show q+1 ≤ U from lt)
  obtain ⟨w,dist,mean,upper⟩ := reset s.reg s.integral a.A a.adm y good a.v z a.norm.2
    small bill.2.1 a.mean bl bu (enough s.reg q) low' top le_rfl
  rw [← cost_step] at mean
  refine ⟨⟨lt,_,good,?_,?_,a.cover.trans (ball_mono_set inc),w,?_,mean,y,
    subset_ball (start_letter s.reg) (Finset.mem_insert_self _ _),nt,?_,
    upper.trans hi,upper.trans dec⟩⟩
  · have size := (Finset.card_insert_le y (insert y⁻¹ a.A)).trans
      (Nat.add_le_add_right (Finset.card_insert_le y⁻¹ a.A) _)
    have b := Nat.cast_le (α:=ℝ) |>.mpr size
    push_cast at b ⊢
    linarith only [a.small,b]
  · intro u hu
    simp only [Finset.mem_insert] at hu
    rcases hu with rfl|rfl|hu
    · exact mem
    · exact mem_ball_inv mem
    exact a.short hu
  · have h := l2Norm_add_le (w-a.v) (a.v-v₀)
    rw [sub_add_sub_cancel] at h
    linarith only [dist,a.near,h,bill.2.2.2.2]
  · intro E hE
    exact test E ⟨hE.projection,hE.nonzero,hE.small,fun _ hu =>
      hE.almost _ (Finset.union_subset_union (Finset.Subset.refl _) inc hu)⟩

omit a in
theorem impossible (start : Entry s 0) : False := by
  have all (j : ℕ) (le : j ≤ U) : Nonempty (Entry s j) := by
    induction j with
    | zero => exact ⟨start⟩
    | succ j ih => exact (ih (by omega)).elim fun b => b.successor le
  obtain ⟨b⟩ := all U le_rfl
  have h := exp_le_exp.mp (b.lower.trans b.decay)
  linarith only [h,show (100:ℝ) ≤ U by exact_mod_cast s.large]

end Entry
end BabaiDiameter.LogLog.Window
