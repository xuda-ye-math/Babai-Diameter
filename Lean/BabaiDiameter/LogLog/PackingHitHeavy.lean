import BabaiDiameter.LogLog.PackingPrediction

/-! Heavy transitions of a random permutation. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open scoped Classical

def heavy {G I : Type} [Group G] [Fintype I] (p : G →* Equiv.Perm I) (B : ℝ) (ν : Law G) :=
  ∑ i : I, ν.pr (fun x => 1/B^100 < ν.pr (fun y => p y i = p x i))

namespace Hit

variable {X G I : Type} [Group G] {α : ℝ}

def Hot (ν : Law X) (f : X → I) (α : ℝ) (x : X) :=
  α < ν.pr (fun y => f y = f x)

theorem not_hot (ν : Law X) (f : X → I) (ap : 0 ≤ α) (j : I) :
    ν.pr (fun x => ¬ Hot ν f α x ∧ f x = j) ≤ α := by
  by_cases h : α < ν.pr (fun y => f y = j)
  · have e : (fun x => ¬ Hot ν f α x ∧ f x = j) = fun _ : X => False := by
      ext x
      refine iff_false_intro ?_
      intro hx
      exact hx.1 (by unfold Hot; rw [hx.2]; exact h)
    rwa [e,Law.pr_false]
  · exact (ν.pr_mono (fun _ h => h.2)).trans (not_lt.mp h)

variable [Fintype I]

def targets (ν : Law X) (f : X → I) (α : ℝ) : Finset I :=
  Finset.univ.filter (fun j => α < ν.pr (fun y => f y = j))

theorem card_targets (ν : Law X) (f : X → I) (ap : 0 < α) :
    ((targets ν f α).card:ℝ) ≤ 1/α := by
  rw [le_div_iff₀ ap]
  calc
    _ = ∑ _j ∈ targets ν f α, α := by simp
    _ ≤ ∑ j ∈ targets ν f α, (ν.map f).mass j := by
      apply Finset.sum_le_sum
      intro j h
      rw [Law.mass_map]
      exact ((Finset.mem_filter.mp h).2).le
    _ ≤ 1 := by rw [← Law.pr_mem]; exact Law.pr_le_one _ _

theorem hot_list (ν : Law X) (f : X → I) (α : ℝ) :
    ν.pr (Hot ν f α) = ν.pr (fun x => f x ∈ targets ν f α) := by
  apply Law.pr_congr
  intro x
  simp [Hot,targets]

theorem inverse (p : G →* Equiv.Perm I) (B : ℝ) (ν : Law G) :
    heavy p B ν = ∑ q, ν.pr (Hot ν (fun y => (p y)⁻¹ q) (1/B^100)) := by
  let A (q : I) (x : G) := Hot ν (fun y => p y q) (1/B^100) x
  let C (q : I) (x : G) := Hot ν (fun y => (p y)⁻¹ q) (1/B^100) x
  change (∑ q, ν.pr (A q)) = ∑ q, ν.pr (C q)
  simp only [Law.pr_eq]
  rw [← Law.ex_sum _ _ (fun q x => if A q x then (1:ℝ) else 0),
    ← Law.ex_sum _ _ (fun q x => if C q x then (1:ℝ) else 0)]
  apply Law.ex_congr
  intro x
  rw [← Equiv.sum_comp (p x) (fun q => if C q x then (1:ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro q _
  have eq : C (p x q) x ↔ A q x := by
    unfold A C Hot
    have e (y : G) : (p y)⁻¹ (p x q) = (p x)⁻¹ (p x q) ↔ p y q = p x q := by
      rw [Equiv.Perm.inv_eq_iff_eq]; simp [eq_comm]
    rw [Law.pr_congr ν e]
  simp only [eq]

end Hit
end BabaiDiameter.LogLog.Packing
