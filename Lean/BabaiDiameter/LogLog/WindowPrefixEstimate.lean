import BabaiDiameter.LogLog.WindowPrefixRenewal

/-! Expected prefix failures under the old walk, with the survival tail kept separate. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Prefix
open Finset Vtlean.NonVN
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {A : Finset G}
  {x : G} {a h : ℝ}

theorem majorant (ha : 1 < a) (old : A.Nonempty) (new : (enlarged A x).Nonempty)
    (v : G → ℝ) (hp : 0 ≤ h) (n : ℕ) :
    let μ := geometric (unifOn A old) ha
    let ν := geometric (unifOn (enlarged A x) new) ha
    ∃ u : G → ℝ, (∀ g, 0 ≤ u g) ∧
      (∀ g, ν.pr (fun w => depth h n < orb v x (g * w)) ≤ u g + survival a ^ n) ∧
      μ.ex u ≤ n * μ.pr (fun g => h < orb v x g) := by
  intro μ ν
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ => le_rfl, fun g => ?_, ?_⟩
    · rw [pow_zero, zero_add]
      exact ν.pr_le_one _
    · rw [Law.ex_const, Nat.cast_zero, zero_mul]
  | succ n ih =>
    obtain ⟨u, nn, bound, cost⟩ := ih
    let σ := unifOn (enlarged A x) new
    let f := fun g => survival a * σ.ex (fun s => u (g * skip A s))
    refine ⟨fun g => (if h < orb v x g then 1 else 0) + f g, ?_,
      renewal ha new hp n u nn bound, ?_⟩
    · intro g
      exact add_nonneg (by split <;> norm_num)
        (mul_nonneg (survival_pos ha).le (σ.ex_nonneg _ fun _ => nn _))
    · have sub : A ⊆ enlarged A x := fun _ hs =>
        mem_insert_of_mem (mem_insert_of_mem hs)
      have cmp : μ.ex f ≤ μ.ex u := subinvariant ha old new sub u nn
      rw [Law.ex_add, ← Law.pr_eq, Nat.cast_succ, add_mul, one_mul, add_comm _ (μ.pr _)]
      exact add_le_add le_rfl (cmp.trans cost)

theorem probability (ha : 1 < a) (old : A.Nonempty) (new : (enlarged A x).Nonempty)
    (v : G → ℝ) (hp : 0 ≤ h) (n : ℕ) :
    let μ := geometric (unifOn A old) ha
    let ν := geometric (unifOn (enlarged A x) new) ha
    ν.pr (fun w => depth h n < orb v x w) ≤
      a * n * μ.pr (fun g => h < orb v x g) + survival a ^ n := by
  intro μ ν
  obtain ⟨u, nn, bound, cost⟩ := majorant ha old new v hp n
  have first := bound 1
  simp only [one_mul] at first
  apply first.trans
  rw [mul_assoc]
  exact add_le_add ((start _ ha u nn).trans
    (mul_le_mul_of_nonneg_left cost (zero_le_one.trans ha.le))) le_rfl

end BabaiDiameter.LogLog.Window.Prefix
