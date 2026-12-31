import BabaiDiameter.LogLog.PackingBalanceCoupling
import BabaiDiameter.LogLog.PackingBalanceHigh

/-! Partitioning points by local mass with a single designation valid for all admissible couplings. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Real Finset Balance
open scoped Classical

theorem balance {I : Type} [Fintype I] [DecidableEq I] (p : Law I) (pp : ∀ i, 0 < p.mass i)
    (ρ : I → I → ℝ) (nn : ∀ i j, 0 ≤ ρ i j) (refl : ∀ i, ρ i i = 0)
    (symm : ∀ i j, ρ i j = ρ j i) (tri : ∀ i j l, ρ i l ≤ ρ i j + ρ j l)
    (diam : ∀ i j, ρ i j ≤ 2) {k d N : ℝ} (big : 10^30 ≤ k)
    (size : (Fintype.card I:ℝ) ≤ d) (upper : Real.log d ≤ k^2/10)
    (nb : k^1000 ≤ N) (psd : ∀ c : I → ℝ, 0 ≤ ∑ i, ∑ j, c i*c j*exp (-(ρ i j)^2*k^80)) :
    ∃ (H : Finset I) (b : I → I), ((H.image b).card:ℝ) ≤ 4*d/k^4 ∧
      (∀ i ∈ H, ∀ j ∈ H, b i = b j → ρ i j ≤ 1/k^30) ∧
      (∀ i, i ∉ H → p.pr (fun j => ρ i j ≤ 1/k^81) ≤ 8*k^4/d) ∧
      ∀ (ν : Law (I × I)) (R : I → I → Prop), ν.map Prod.fst = p → ν.map Prod.snd = p →
      (∀ i j a b, R i j → R a b → |ρ i a - ρ j b| ≤ 1/N^100) →
      ν.pr (fun x => ¬ R x.1 x.2) ≤ 1/N^100 →
      ν.pr (fun x => ¬ (R x.1 x.2 ∧ (x.1 ∈ H ↔ x.2 ∈ H))) ≤ 1/N^8 := by
  have _ : Nonempty I := ⟨p.support_nonempty.choose⟩
  have dp : 0 < d := lt_of_lt_of_le (by exact_mod_cast Fintype.card_pos (α := I)) size
  have kp : 0 < k := by linarith only [big]
  have nl := n_large big nb
  have np : 0 < N := by linarith only [nl]
  have cp : 0 < k^4/d := div_pos (pow_pos kp _) dp
  obtain ⟨b,a⟩ := balanced p pp refl symm k
  obtain ⟨t,lo,hi,strip⟩ := threshold p (fun i => score (b i)) cp
    (one_div_pos.mpr (pow_pos np 12)) (pow_pos np 9) (grid nl)
  let H := univ.filter (fun i => t ≤ score (b i))
  have mem (i : I) : i ∈ H ↔ t ≤ score (b i) := by simp [H]
  have balls (i : I) (h : i ∈ H) : (k^4/d)/4 ≤ p.pr (fun j => ρ i j ≤ 1/k^39) :=
    high big size upper refl pp a psd i (lo.trans ((mem i).mp h))
  obtain ⟨f,card,dist⟩ := cover p H (one_div_pos.mpr (pow_pos kp 39)).le refl symm tri cp balls
  refine ⟨H,f,?_,?_,?_,?_⟩
  · rwa [div_div_eq_mul_div] at card
  · exact fun i ih j jh e => (dist i ih j jh e).trans (diameter_cost big)
  · intro i ih
    exact low big nn refl symm tri diam a i ((not_le.mp ((mem i).not.mp ih)).le.trans hi)
  · intro ν R left right relation bad
    simp only [mem]
    exact coupling big nb nn diam a psd lo hi strip ν R left right relation bad

end BabaiDiameter.LogLog.Packing
