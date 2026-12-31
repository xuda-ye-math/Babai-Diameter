import BabaiDiameter.LogLog.DepthSelectEntropy

/-! A distribution on the selected rows of a table induces a law at
every column. Optimize the weighted sum of the column entropies. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Depth.Selection
open Real Finset
variable {α J : Type} [Fintype J]
  (σ : α → Equiv.Perm J) (w : J → ℝ)

def score (p : Law α) := ∑ y, w y * H (p.map fun x => σ x y)

def scores (C : Finset α) : Set ℝ :=
  {s | ∃ p : Law α, p.support ⊆ C ∧ score σ w p = s}

def value (C : Finset α) : ℝ := sSup (scores σ w C)

private theorem feasible {C : Finset α} (ne : C.Nonempty) : (scores σ w C).Nonempty := by
  obtain ⟨x,hx⟩ := ne
  exact ⟨_,Law.pure x,by simpa using hx,rfl⟩

variable [Nonempty J] (nn : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)

include nn mass in
private theorem score_max (C : Finset α) :
    log (Fintype.card J) ∈ upperBounds (scores σ w C) := by
  rintro _ ⟨p,_,rfl⟩
  calc
    score σ w p ≤ ∑ y, w y * log (Fintype.card J) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (H_bound _) (nn y)
    _ = _ := by rw [← sum_mul,mass,one_mul]

include nn mass in
theorem value_le {C : Finset α} (ne : C.Nonempty) :
    value σ w C ≤ log (Fintype.card J) :=
  csSup_le (feasible σ w ne) fun _ h => score_max σ w nn mass C h

include nn mass in
theorem value_ge {C : Finset α} (ne : C.Nonempty) :
    0 ≤ value σ w C := by
  obtain ⟨s,hs⟩ := feasible σ w ne
  apply le_trans _ (le_csSup ⟨_,score_max σ w nn mass C⟩ hs)
  obtain ⟨p,_,rfl⟩ := hs
  exact sum_nonneg fun y _ => mul_nonneg (nn y) (H_nonneg _)

variable [DecidableEq J]

def missed (C D : Finset α) :=
  ∑ y, if (∃ x ∈ C, ∃ x' ∈ D, σ x y = σ x' y) then 0 else w y

omit [Nonempty J] in
include nn in
private theorem score_gain {C D : Finset α} {p q : Law α}
    (cp : p.support ⊆ C) (dq : q.support ⊆ D) :
    score σ w p + score σ w q + missed σ w C D ≤ 2 * score σ w (mix p q) := by
  unfold score missed
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro y _
  let f := fun x => σ x y
  rw [← mul_add,mul_left_comm]
  split
  · rw [add_zero]
    exact mul_le_mul_of_nonneg_left (H_mix p q f) (nn y)
  · next sep =>
    have h : ∀ x ∈ p.support, ∀ x' ∈ q.support, f x ≠ f x' :=
      fun x hx x' hx' e => sep ⟨x,cp hx,x',dq hx',e⟩
    rw [← mul_add_one]
    exact mul_le_mul_of_nonneg_left (H_split p q f h) (nn y)

include nn mass in
theorem value_gain {E C D : Finset α} (ce : C ⊆ E) (de : D ⊆ E)
    (cn : C.Nonempty) (dn : D.Nonempty) :
    value σ w C + value σ w D + missed σ w C D ≤ 2 * value σ w E := by
  apply (le_sub_iff_add_le).mp
  apply (le_sub_iff_add_le).mp
  apply csSup_le (feasible σ w cn)
  rintro _ ⟨p,hp,rfl⟩
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
  apply csSup_le (feasible σ w dn)
  rintro _ ⟨q,hq,rfl⟩
  rw [le_sub_iff_add_le,add_comm,le_sub_iff_add_le]
  apply le_trans (score_gain σ w nn hp hq)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact le_csSup ⟨_,score_max σ w nn mass E⟩
    ⟨mix p q,mix_support p q E (hp.trans ce) (hq.trans de),rfl⟩

end BabaiDiameter.LogLog.Depth.Selection
