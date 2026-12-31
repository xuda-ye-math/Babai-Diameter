import BabaiDiameter.LogLog.PackingTransportCoupling

/-! Counting blocks using their mass, extending permutations by the identity off the set of labels. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Transport
open Real Finset
open scoped Classical

variable {I : Type} [DecidableEq I] {D : Finset I} {b : I → I} {p : Law I}
  {σ τ κ : Equiv.Perm I} {k d M : ℝ}

private theorem partition (p : Law I) (D : Finset I) (b : I → I) (A : Finset I) :
    ∑ j ∈ A, p.pr (fun i => i ∈ D ∧ b i = j) = p.pr (fun i => i ∈ D ∧ b i ∈ A) := by
  rw [← Law.ex_card_filter p A (fun j i => i ∈ D ∧ b i = j),Law.pr_eq]
  apply Law.ex_congr
  intro i
  by_cases hi : i ∈ D
  · by_cases m : b i ∈ A <;> simp [hi,m,filter_eq]
  · simp [hi]

variable [Fintype I]

theorem discard (mass : ∀ j ∈ D.image b, p.pr (fun i => i ∈ D ∧ b i = j) ≤ 8*k^4/d)
    (dp : 0 < d) : p.pr (fun i => i ∈ D) ≤ (Fintype.card I:ℝ)*(8*k^4/d) := by
  have m := sum_le_sum (s := D.image b) mass
  rw [partition,sum_const,nsmul_eq_mul] at m
  refine le_trans ?_ (m.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_univ _)) (by positivity)))
  exact p.pr_mono fun i hi => ⟨hi,mem_image_of_mem b hi⟩

def extend (A : Finset I) (e : Equiv.Perm I) : Equiv.Perm I := by
  by_cases h : ∀ i ∈ A, e i ∈ A
  · let f (i : I) := if i ∈ A then e i else i
    have inj : Function.Injective f := by
      intro i j eq
      by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [f,hi,hj] at eq
      · exact eq
      · exact (hj (eq ▸ h i hi)).elim
      · exact (hi (eq.symm ▸ h j hj)).elim
      · exact eq
    exact Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  · exact 1

theorem inside {A : Finset I} (pres : ∀ i ∈ A, σ i ∈ A) {i : I} (mem : i ∈ A) :
    extend A σ i = σ i := by
  unfold extend
  split
  · change (if i ∈ A then σ i else i) = _
    exact ite_eq_left mem
  · contradiction

theorem outside {A : Finset I} (σ : Equiv.Perm I) {i : I} (mem : i ∉ A) :
    extend A σ i = i := by
  unfold extend
  split
  · change (if i ∈ A then σ i else i) = _
    exact ite_eq_right mem
  · rfl

theorem mismatch (mass : ∀ j ∈ D.image b, 1/(2*k^50*d) ≤ p.pr (fun i => i ∈ D ∧ b i = j))
    (s : ∀ j ∈ D.image b, σ j ∈ D.image b) (t : ∀ j ∈ D.image b, τ j ∈ D.image b)
    (r : ∀ j ∈ D.image b, κ j ∈ D.image b)
    (fail : p.pr (fun i => i ∈ D ∧ τ (σ (b i)) ≠ κ (b i)) ≤ 6 / M^3) :
    ((univ.filter fun j => extend (D.image b) κ j ≠
      extend (D.image b) τ (extend (D.image b) σ j)).card:ℝ) * (1/(2*k^50*d)) ≤ 6/M^3 := by
  let A := D.image b
  let C := univ.filter fun j => extend A κ j ≠ extend A τ (extend A σ j)
  have bad (i : I) (m : i ∈ C) : i ∈ A ∧ τ (σ i) ≠ κ i := by
    have e := (mem_filter.mp m).2
    by_cases h : i ∈ A
    · rw [inside r h,inside s h,inside t (s i h)] at e
      exact ⟨h,e.symm⟩
    · rw [outside κ h,outside σ h,outside τ h] at e
      exact (e rfl).elim
  have m := sum_le_sum (s := C) (fun j hj => mass j (bad j hj).1)
  rw [partition,sum_const,nsmul_eq_mul] at m
  exact m.trans ((p.pr_mono fun i hi => ⟨hi.1,(bad _ hi.2).2⟩).trans fail)

end BabaiDiameter.LogLog.Packing.Transport
