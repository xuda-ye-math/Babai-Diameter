import BabaiDiameter.Conjugacy.Kernel

/-! Pointwise multiplicities of conjugation on subsets of a finite set. -/
set_option autoImplicit false
namespace BabaiDiameter.Conjugacy
open Finset Real
variable {G : Type*} [Group G] {B T : Finset G} {x : G} {c : ℝ}

def Central (B : Finset G) (x : G) (c : ℝ) : Prop :=
  ∃ C : Finset G, (C.card:ℝ) ≤ c ∧
    ∀ u ∈ B, ∀ v ∈ B, (u*v⁻¹)*x = x*(u*v⁻¹) → u*v⁻¹ ∈ C

theorem comm_of_conj {u v : G} (e : u⁻¹*x*u = v⁻¹*x*v) :
    (u*v⁻¹)*x = x*(u*v⁻¹) := by
  calc
    _ = u*(v⁻¹*x*v)*v⁻¹ := by group
    _ = _ := by rw [← e]; group

theorem Central.nn (h : Central B x c) : 0 ≤ c := by
  obtain ⟨C,hc,_⟩ := h
  exact (Nat.cast_nonneg _).trans hc

theorem Central.card (h : Central B x c) (sub : T ⊆ B)
    (one : ∀ u ∈ T, ∀ v ∈ T, u⁻¹*x*u = v⁻¹*x*v) : (T.card:ℝ) ≤ c := by
  obtain ⟨C,hc,range⟩ := h
  apply le_trans _ hc
  norm_cast
  by_cases a : T.Nonempty
  · obtain ⟨v,hv⟩ := a
    apply card_le_card_of_injOn (fun u => u*v⁻¹)
    · exact fun u hu => range u (sub hu) v (sub hv) (comm_of_conj (one u hu v hv))
    · exact fun _ _ _ _ e => mul_right_cancel e
  · simp [not_nonempty_iff_eq_empty.mp a]

theorem Central.mass (h : Central B x c) (sub : T ⊆ B) (μ : Law G)
    (E : G → Prop) (maps : ∀ u ∈ T, E (u⁻¹*x*u)) :
    ∑ u ∈ T, μ.mass (u⁻¹*x*u) ≤ c * μ.pr E := by
  classical
  simp only [Law.mass_def,Law.pr_eq]
  rw [← Law.ex_sum μ T (fun u y => if y = u⁻¹*x*u then 1 else 0),← Law.ex_const_mul]
  apply μ.ex_mono
  intro y
  rw [sum_boole]
  split
  · rw [mul_one]
    apply h.card (filter_subset _ _ |>.trans sub)
    exact fun u hu v hv => (mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2
  · rename_i hn
    have empty : (T.filter fun u => y = u⁻¹*x*u) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      exact hn ((mem_filter.mp hu).2.symm ▸ maps u (mem_filter.mp hu).1)
    rw [empty,card_empty,Nat.cast_zero,mul_zero]

theorem Data.N_le (d : Data G) (h : Central d.B x c) :
    d.N x ≤ d.M*c := by
  apply mul_le_mul_of_nonneg_left _ d.M_pos.le
  simpa using h.mass (Subset.refl d.B) (diffLaw d.ν) (fun _ => True) (by simp)

end BabaiDiameter.Conjugacy
