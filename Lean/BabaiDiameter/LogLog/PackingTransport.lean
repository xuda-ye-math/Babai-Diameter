import BabaiDiameter.LogLog.PackingTransportSame
import BabaiDiameter.LogLog.PackingApprox

/-! Counting transport records by an approximate action on the ambient index set. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Real Finset Transport
open scoped Classical

theorem transport {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    (V : BallSystem G) {t : ℕ} (sol : Layers.term (⊤ : Subgroup G) t = ⊥) (p : Law I)
    (ρ : I → I → ℝ) (tri : ∀ i j l, ρ i l ≤ ρ i j + ρ j l) (symm : ∀ i j, ρ i j = ρ j i)
    (refl : ∀ i, ρ i i = 0) {k d B M : ℝ} (big : 10^30 ≤ k) (dp : 1 ≤ d)
    (size : (Fintype.card I:ℝ) ≤ d) (kb : k^2 ≤ B) (bd : Real.log d ≤ B) (dep : (2:ℝ)^t ≤ B)
    (huge : B^10000000 ≤ M) (D : Finset I) (b : I → I)
    (mass : ∀ j ∈ D.image b, 1/(2*k^50*d) ≤ p.pr (fun i => i ∈ D ∧ b i = j) ∧
      p.pr (fun i => i ∈ D ∧ b i = j) ≤ 8*k^4/d)
    (small : ∀ i ∈ D, ∀ j ∈ D, b i = b j → ρ i j ≤ 1/k^120)
    (R : G → I → I → Prop)
    (dist : ∀ g ∈ V.sets (2*M), ∀ i j a c, R g i j → R g a c → |ρ i a-ρ j c| ≤ 1/M^1000)
    (e : G → Equiv.Perm I) (E : G → Finset I)
    (maps : ∀ g ∈ V.sets (2*M), (∀ j ∈ D.image b, e g j ∈ D.image b) ∧
      p.pr (fun i => i ∈ D ∧ i ∉ E g) ≤ 1/M^3 ∧ ∀ i ∈ D, i ∈ E g →
      (∃ j ∈ D, R g i j ∧ b j = e g (b i)) ∧ (∀ j ∈ D, R g i j → b j = e g (b i)))
    (couple : ∀ g ∈ V.sets (2*M), ∀ h ∈ V.sets (2*M), h*g ∈ V.sets (2*M) →
      ∃ ν : Law (I × I × I), ν.map Prod.fst = p ∧ ν.map (fun x => x.2.1) = p ∧
      ν.map (fun x => x.2.2) = p ∧ ν.pr (fun x => ¬ (R g x.1 x.2.1 ∧ R h x.2.1 x.2.2 ∧
        R (h*g) x.1 x.2.2)) ≤ 1/M^1000 ∧ ν.pr (fun x => x.1 ∈ D ∧ x.2.1 ∉ D) ≤ 1/M^3 ∧
      ν.pr (fun x => x.1 ∈ D ∧ x.2.2 ∉ D) ≤ 1/M^3) :
    ∃ (D' : Finset I) (c : G → Equiv.Perm I), D' ⊆ D ∧
      p.pr (fun i => i ∈ D ∧ i ∉ D') ≤ 1/k^40 ∧ log (((V.sets 2).image c).card:ℝ) ≤ 10^26*d ∧
      ∀ g ∈ V.sets 2, ∀ h ∈ V.sets 2, c g = c h →
      p.pr (fun i => i ∈ D' ∧ ¬ ((∃ j, R g i j) ∧ (∃ j, R h i j) ∧
        ∀ j l, R g i j → R h i l → ρ j l ≤ 1/k^30)) ≤ 1/k^30 := by
  have kp : 0 < k := by linarith only [big]
  have dp' := zero_lt_one.trans_le dp
  have large := room big kb huge
  have ml := mp big large
  have sub : V.sets 2 ⊆ V.sets (2*M) := V.mono (by linarith only [ml])
  rcases le_total (M * Fintype.card I) d with sparse|fit
  · refine ⟨∅,fun _ => 1,empty_subset _,?_,?_,?_⟩
    · simp only [notMem_empty,not_false_eq_true,and_true]
      exact (discard (fun j h => (mass j h).2) dp').trans
        (discard_cost big large dp' (Nat.cast_nonneg _) sparse)
    · have ne : (V.sets 2).Nonempty := ⟨1,V.one (by norm_num)⟩
      rw [image_const ne (1 : Equiv.Perm I),card_singleton,Nat.cast_one,log_one]
      positivity
    · intro g _ h _ _
      simp only [notMem_empty,false_and,Law.pr_false]
      positivity
  have _ : Nonempty I := ⟨p.support_nonempty.choose⟩
  have n : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  let c (g : G) := extend (D.image b) (e g)
  have match' : ∀ g ∈ V.sets (2*M), Match p D b M (R g) (e g) (E g) :=
    fun g h => (maps g h).2
  refine ⟨D,c,Subset.rfl,?_,?_,?_⟩
  · simp only [and_not_self,Law.pr_false]
    positivity
  · have bd' := (log_le_log n size).trans bd
    refine (approximation V sol (major big kb) dep bd' huge c ?_).trans
      (mul_le_mul_of_nonneg_left size (by norm_num))
    intro g hg h hh hgh
    have fail := failure ml (match' g hg) (match' h hh) (match' _ hgh) (couple g hg h hh hgh)
    exact counting_cost big large dp' fit (mismatch (fun j hj => (mass j hj).1)
      (maps g hg).1 (maps h hh).1 (maps _ hgh).1 fail)
  · intro g hg h hh eq
    exact same big large (match' g (sub hg)) (match' h (sub hh))
      (maps _ (sub hg)).1 (maps _ (sub hh)).1 eq tri symm refl small
      (dist g (sub hg)) (dist h (sub hh))

end BabaiDiameter.LogLog.Packing
