import BabaiDiameter.LogLog.PackingCodesHigh

/-! Combine the two records into one code for the relation on all but
a small set of sources. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Real Finset
open scoped Classical

namespace Codes

theorem relation {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    (V : BallSystem G) {t : ℕ} (sol : Layers.term (⊤ : Subgroup G) t = ⊥)
    (p : Law I) (pp : ∀ i, 0 < p.mass i)
    (ρ : I → I → ℝ) (nn : ∀ i j, 0 ≤ ρ i j) (refl : ∀ i, ρ i i = 0)
    (symm : ∀ i j, ρ i j = ρ j i) (tri : ∀ i j l, ρ i l ≤ ρ i j + ρ j l)
    (diam : ∀ i j, ρ i j ≤ 2) {k d B M : ℝ} (big : 10^30 ≤ k) (dp : 1 ≤ d)
    (size : (Fintype.card I:ℝ) ≤ d) (upper : Real.log d ≤ k^2/10)
    (kb : k^2 ≤ B) (dep : (2:ℝ)^t ≤ B) (huge : B^10000000 ≤ M)
    (psd : ∀ c : I → ℝ, 0 ≤ ∑ i, ∑ j, c i*c j*Real.exp (-(ρ i j)^2*k^80))
    (R : G → I → I → Prop)
    (dist : ∀ g ∈ V.sets (2*M), ∀ i j a c, R g i j → R g a c → |ρ i a-ρ j c| ≤ 1/M^1000)
    (couple : ∀ g ∈ V.sets (2*M), ∀ h ∈ V.sets (2*M), h*g ∈ V.sets (2*M) →
      ∃ ν : Law (I × I × I), ν.map Prod.fst = p ∧ ν.map (fun x => x.2.1) = p ∧
      ν.map (fun x => x.2.2) = p ∧ ν.pr (fun x => ¬ (R g x.1 x.2.1 ∧ R h x.2.1 x.2.2 ∧
        R (h*g) x.1 x.2.2)) ≤ 1/M^1000) :
    ∃ (C : Type) (_ : Fintype C) (c : G → C),
      log (((V.sets 2).image c).card:ℝ) ≤ 10^28*d ∧
      ∀ g ∈ V.sets 2, ∀ h ∈ V.sets 2, c g = c h →
        p.pr (fun i => ¬∀ j l, R g i j → R h i l → ρ j l ≤ 4/k^30) ≤ 4/k^30 := by
  obtain ⟨a⟩ := partition p pp ρ nn refl symm tri diam big size upper (room big kb huge) psd
  obtain ⟨c,card,light⟩ := a.light sol symm tri refl big dp size upper kb dep huge dist couple
  obtain ⟨u,high⟩ := a.high big (Transport.room big kb huge) symm tri dist
  let C := Equiv.Perm I × ((a.H.image a.label) → I)
  refine ⟨C,inferInstance,fun g => (c g,u g),?_,?_⟩
  · convert a.count_all big dp size upper c card u using 5
  intro g hg h hh eq
  have kp : 0 < k := by linarith
  have large : 1/k^30 ≤ 4/k^30 :=
    div_le_div_of_nonneg_right (by norm_num) (pow_nonneg kp.le _)
  apply le_trans _ (light g hg h hh (congrArg Prod.fst eq))
  apply p.pr_mono
  intro i fail
  exact ⟨fun hi => fail (high g hg h hh (congrArg Prod.snd eq) i hi),
    fun good => fail (fun j l hj hl => (good j l hj hl).trans large)⟩

end Codes
end BabaiDiameter.LogLog.Packing
