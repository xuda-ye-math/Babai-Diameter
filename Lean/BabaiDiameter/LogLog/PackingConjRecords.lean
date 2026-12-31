import BabaiDiameter.LogLog.PackingConjLinks

/-! Recording the effect of conjugation using the packing code. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real Finset Quantum
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace Conj

variable {G I J : Type} {k d M T : ℝ}

variable [Group G] [Fintype G] {r : ℝ} {A : Finset G} {μ : Law G} {p : Law I}
  {w : I → G → ℂ} {V : BallSystem G}
  (O : Observations V A μ p w M r) (D : Compression μ p w J r)

theorem couple (short : 11*r ≤ 1/M^1000)
    (g : G) (hg : g ∈ V.sets (2*M)) (h : G) (hh : h ∈ V.sets (2*M))
    (hp : h*g ∈ V.sets (2*M)) :
    ∃ ν : Law (J × J × J), ν.map Prod.fst = p.map D.τ ∧ ν.map (fun x => x.2.1) = p.map D.τ ∧
      ν.map (fun x => x.2.2) = p.map D.τ ∧
      ν.pr (fun x => ¬ (relation O D g x.1 x.2.1 ∧ relation O D h x.2.1 x.2.2 ∧
        relation O D (h*g) x.1 x.2.2)) ≤ 1/M^1000 := by
  obtain ⟨ν,l,m,u,bad⟩ := sample_links O D g hg h hh hp
  refine ⟨ν.map (fun x => (D.τ x.1,D.τ x.2.1,D.τ x.2.2)),?_,?_,?_,?_⟩
  · simpa only [Law.map_map] using congrArg (fun p' => p'.map D.τ) l
  · simpa only [Law.map_map] using congrArg (fun p' => p'.map D.τ) m
  · simpa only [Law.map_map] using congrArg (fun p' => p'.map D.τ) u
  rw [Law.pr_map]
  refine le_trans (ν.pr_mono ?_) (bad.trans short)
  rintro ⟨i,j,l⟩ miss ⟨a,b,c⟩
  exact miss ⟨⟨i,j,rfl,rfl,a⟩,⟨j,l,rfl,rfl,b⟩,⟨i,l,rfl,rfl,c⟩⟩

def available (O : Observations V A μ p w M r) (D : Compression μ p w J r)
    (g : G) (i : I) := ∃ j, Link O D g i j ∧ O.test j

def pick (O : Observations V A μ p w M r) (D : Compression μ p w J r) (g : G) (i : I) :=
  if h : available O D g i then Classical.choose h else i

theorem picked (g : G) (i : I) (h : available O D g i) :
    Link O D g i (pick O D g i) ∧ O.test (pick O D g i) := by
  rw [pick,dite_eq_left h]
  exact Classical.choose_spec h

theorem exceptional (mp : 1 ≤ M) (g : G) (hg : g ∈ V.sets 2) :
    p.pr (fun i => ¬ available O D g i) ≤ (11 + (A.card:ℝ))*r := by
  have z := V.mono (show 2 ≤ 2*M by linarith) hg
  obtain ⟨ν,l,m,_,bad⟩ := sample_links O D g z 1 (V.one (by linarith)) (by simpa using z)
  have q := O.loss
  rw [← show (ν.map (fun x => x.2.1)).pr (fun i => ¬O.test i) = p.pr (fun i => ¬O.test i) by rw [m],Law.pr_map] at q
  rw [← show (ν.map Prod.fst).pr (fun i => ¬available O D g i) = p.pr (fun i => ¬ available O D g i) by rw [l],Law.pr_map,add_mul]
  refine le_trans (ν.pr_le_add ?_) (add_le_add bad q)
  intro x h
  by_cases ht : O.test x.2.1
  · exact Or.inl (fun h' => h ⟨x.2.1,h'.1,ht⟩)
  exact Or.inr ht

theorem selected (g : G) (i : I) (hi : available O D g i)
    (h : G) (j : I) (hj : available O D h j) (a : A) :
    ‖shift w g i a-shift w h j a‖ ≤
      4*metric D (D.τ (pick O D g i)) (D.τ (pick O D h j)) + 6*r := by
  obtain ⟨⟨_,_,ni,li⟩,ti⟩ := picked O D g i hi
  obtain ⟨⟨_,_,nj,lj⟩,tj⟩ := picked O D h j hj
  rw [← li _ (Or.inr a.property),← lj _ (Or.inr a.property)]
  have n := phase_nn μ (D.W (D.τ (pick O D g i))) (D.W (D.τ (pick O D h j)))
  have e := (abs_sub_le_iff.mp (approximate D ni nj)).1
  have f := O.detect _ _ ti tj a a.property
  unfold metric at *
  linarith only [n,e,f]

include O D in
theorem records [Fintype I] [Fintype J] {t : ℕ} {B : ℝ}
    (sol : Layers.term (⊤ : Subgroup G) t = ⊥)
    (big : 10^30 ≤ k) (dp : 1 ≤ d) (bound : (Fintype.card J:ℝ) ≤ 4*d)
    (size : log (4*d) ≤ k^2/10) (kb : k^2 ≤ B) (dep : (2:ℝ)^t ≤ B)
    (huge : B^10000000 ≤ M) (few : (A.card:ℝ) ≤ k)
    (mp : 1 ≤ M) (rp : 0 < r) (short : 11*r ≤ 1/M^1000)
    (loss : (11+k)*r ≤ 1/k^30) (close : 6*r ≤ 1/k^25) :
    ∃ (C : Type) (_ : Fintype C) (c : G → C),
      log (((V.sets 2).image c).card:ℝ) ≤ 10^28*(4*d) ∧
      ∀ g ∈ V.sets 2, ∀ h ∈ V.sets 2, c g = c h → ∀ a : A,
        p.ex (fun i => ‖shift w g i a-shift w h i a‖^2) ≤ 1/k^20 := by
  have sm : 6*r ≤ 1/M^1000 := by linarith only [rp,short]
  refine codes V sol p D.τ (p.map D.τ) rfl D.pos (metric D)
    (fun i j => phase_nn μ _ _) (fun i => phase_self μ _) (fun i j => phase_symm μ _ _)
    (fun i j l => phase_tri μ _ _ _)
    (fun i j => phase_diam μ _ _ (fun x _ => D.unit i x) (fun x _ => D.unit j x))
    big (by linarith : 1 ≤ 4*d) bound size kb dep huge (phaseDistance_psd μ D.W k)
    (relation O D) (fun g hg a b c e l u => (distort O D g hg a b c e l u).trans sm)
    (couple O D short) (by simpa only [Fintype.card_coe] using few : (Fintype.card A:ℝ) ≤ k)
    (fun g i a => shift w g i a) (fun _ _ i _ => O.unit i _)
    (available O D) ?_ (fun g i => D.τ (pick O D g i)) ?_ ?_
  · intro g hg
    exact (exceptional O D mp g hg).trans
      ((mul_le_mul_of_nonneg_right (add_le_add_right few _) rp.le).trans loss)
  · exact fun g _ i h => ⟨i,_,rfl,rfl,(picked O D g i h).1⟩
  · intro g _ i hi h _ j hj a
    exact (selected O D g i hi h j hj a).trans (add_le_add_right close _)

end Conj
end BabaiDiameter.LogLog.Packing
