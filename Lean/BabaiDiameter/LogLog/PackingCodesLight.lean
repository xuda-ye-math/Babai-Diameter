import BabaiDiameter.LogLog.PackingCodesClusters

/-! Transport on the light blocks. Obtain the action from the pair
marginal with the identity, but estimate its defect on each triple. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Real Finset
open scoped Classical
namespace Codes
variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  {k d B M : ℝ} {V : BallSystem G} {p : Law I} {ρ : I → I → ℝ}
  {R : G → I → I → Prop}

theorem light_cost (big : 10^30 ≤ k) :
    2/k^50 + (1/k^40 + 1/k^30) ≤ 4/k^30 := by
  have kp : 1 ≤ k := by linarith
  have pos := zero_lt_one.trans_le kp
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (pow_pos pos _)
    (pow_le_pow_right₀ kp (by decide : 30 ≤ 50))
  have e := one_div_le_one_div_of_le (pow_pos pos _)
    (pow_le_pow_right₀ kp (by decide : 30 ≤ 40))
  apply le_trans (add_le_add h (add_le_add e le_rfl))
  rw [← add_div,← add_div]
  norm_num

set_option maxRecDepth 4096 in
theorem Parts.light (a : Parts p ρ k d M) {t : ℕ}
    (sol : Layers.term (⊤ : Subgroup G) t = ⊥)
    (symm : ∀ i j, ρ i j = ρ j i) (tri : ∀ i j l, ρ i l ≤ ρ i j + ρ j l)
    (refl : ∀ i, ρ i i = 0) (big : 10^30 ≤ k) (dp : 1 ≤ d)
    (size : (Fintype.card I:ℝ) ≤ d) (upper : log d ≤ k^2/10)
    (kb : k^2 ≤ B) (dep : (2:ℝ)^t ≤ B) (huge : B^10000000 ≤ M)
    (dist : ∀ g ∈ V.sets (2*M), ∀ i j a c, R g i j → R g a c → |ρ i a-ρ j c| ≤ 1/M^1000)
    (couple : ∀ g ∈ V.sets (2*M), ∀ h ∈ V.sets (2*M), h*g ∈ V.sets (2*M) →
      ∃ ν : Law (I × I × I), ν.map Prod.fst = p ∧ ν.map (fun x => x.2.1) = p ∧
      ν.map (fun x => x.2.2) = p ∧ ν.pr (fun x => ¬ (R g x.1 x.2.1 ∧ R h x.2.1 x.2.2 ∧
        R (h*g) x.1 x.2.2)) ≤ 1/M^1000) :
    ∃ c : G → Equiv.Perm I, log (((V.sets 2).image c).card:ℝ) ≤ 10^26*d ∧
      ∀ g ∈ V.sets 2, ∀ h ∈ V.sets 2, c g = c h →
        p.pr (fun i => i ∉ a.H ∧ ¬∀ j l, R g i j → R h i l → ρ j l ≤ 1/k^30) ≤ 4/k^30 := by
  have mp := Transport.mp big (Transport.room big kb huge)
  have triple : ∀ g ∈ V.sets (2*M), ∀ h ∈ V.sets (2*M), h*g ∈ V.sets (2*M) →
      Transport.Coupled p a.D M (R g) (R h) (R (h*g)) := by
    intro g hg h hh comb
    obtain ⟨ν,l,m,r,loss⟩ := couple g hg h hh comb
    obtain ⟨_,_,_,_,first⟩ := a.project ν Prod.fst (fun x => x.2.1) l m (dist g hg)
      ((ν.pr_mono (fun _ hn ok => hn ok.1)).trans loss)
    obtain ⟨_,_,_,_,second⟩ := a.project ν Prod.fst (fun x => x.2.2) l r (dist _ comb)
      ((ν.pr_mono (fun _ hn ok => hn ok.2.2)).trans loss)
    exact ⟨ν,l,m,r,loss,first,second⟩
  have action (g : G) (hg : g ∈ V.sets (2*M)) :
      ∃ (e : Equiv.Perm I) (E : Finset I), (∀ j ∈ a.D.image a.b, e j ∈ a.D.image a.b) ∧
        Transport.Match p a.D a.b M (R g) e E := by
    obtain ⟨ν,l,m,_,loss⟩ := couple g hg 1 (V.one (by positivity)) (by rwa [one_mul])
    obtain ⟨e,E,perm,act,_⟩ := a.project ν Prod.fst (fun x => x.2.1) l m (dist _ hg)
      ((ν.pr_mono (fun _ hn ok => hn ok.1)).trans loss)
    exact ⟨e,E,perm,act⟩
  choose! e E perm act using action
  have bd : log d ≤ B := by linarith only [upper,kb,sq_nonneg k]
  obtain ⟨D,c,sub,discard,card,same⟩ :=
    transport V sol p ρ tri symm refl big dp size kb bd dep huge a.D a.b a.mass a.small
      R dist e E (fun g hg => ⟨perm g hg,act g hg⟩) triple
  refine ⟨c,card,?_⟩
  intro g hg h hh eq
  apply le_trans _ (light_cost big)
  refine (p.pr_le_add ?_).trans (add_le_add a.rare
    ((p.pr_or_le _ _).trans (add_le_add discard (same g hg h hh eq))))
  intro i fail
  by_cases di : i ∈ a.D
  · by_cases d' : i ∈ D
    · exact .inr (.inr ⟨d',fun ok => fail.2 ok.2.2⟩)
    · exact .inr (.inl ⟨di,d'⟩)
  · exact .inl ⟨fail.1,di⟩

end Codes
end BabaiDiameter.LogLog.Packing
