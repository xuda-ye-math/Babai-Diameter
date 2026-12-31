import BabaiDiameter.LogLog.PackingBalanceScales
import BabaiDiameter.LogLog.PackingBalanceStability
import BabaiDiameter.LogLog.PackingBalanceThreshold

/-! Every small-distortion self-coupling preserves the designation away from a common strip. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Balance
open Real Finset
open scoped Classical

variable {I : Type} [Fintype I] {p : Law I} {ρ : I → I → ℝ} {b : I → ℝ} {k N c t : ℝ}

theorem coupling (big : 10^30 ≤ k) (nb : k^1000 ≤ N)
    (nn : ∀ i j, 0 ≤ ρ i j) (diam : ∀ i j, ρ i j ≤ 2)
    (a : Balanced p (kernel ρ k) b) (good : psd (kernel ρ k))
    (lo : c ≤ t) (hi : t ≤ 2*c)
    (strip : p.pr (fun i => |score (b i) - t| ≤ 6*(1/N^12)*c) ≤ 1/N^9)
    (ν : Law (I × I)) (R : I → I → Prop) (left : ν.map Prod.fst = p)
    (right : ν.map Prod.snd = p)
    (dist : ∀ i j a b, R i j → R a b → |ρ i a - ρ j b| ≤ 1/N^100)
    (bad : ν.pr (fun x => ¬ R x.1 x.2) ≤ 1/N^100) :
    ν.pr (fun x => ¬ (R x.1 x.2 ∧ (t ≤ score (b x.1) ↔ t ≤ score (b x.2)))) ≤ 1/N^8 := by
  have nl := n_large big nb
  have np : 0 < N := by linarith only [nl]
  have dp : 0 < 1/N^40 := one_div_pos.mpr (pow_pos np _)
  have hp : 0 < 1/N^12 := one_div_pos.mpr (pow_pos np _)
  let G (x : I × I) := R x.1 x.2
  let P (x y : I × I) := kernel ρ k x.1 y.1
  let Q (x y : I × I) := kernel ρ k x.2 y.2
  have rel : Rel P Q G (1/N^40) := by
    intro x y hx hy
    exact exp_compare (nn _ _) (nn _ _) (diam _ _) (diam _ _)
      dp.le (rec_bound nl _) (tiny_distortion big nb (dist _ _ _ _ hx hy))
  have rel' : Rel Q P G (1/N^40) := by
    intro x y hx hy
    have e := dist _ _ _ _ hx hy
    rw [abs_sub_comm] at e
    exact exp_compare (nn _ _) (nn _ _) (diam _ _) (diam _ _)
      dp.le (rec_bound nl _) (tiny_distortion big nb e)
  have st := stability a good left right rel rel' (bad.trans (negligible_bad nl))
    dp.le (rec_bound nl _) hp.le (rec_bound nl _)
  have le := risk nl _ st
  rw [← left,Law.pr_map] at strip
  refine (ν.pr_le_add ?_).trans ((add_le_add le strip).trans (combine nl))
  intro x hx
  refine or_iff_not_imp_right.mpr ?_
  intro away ok
  exact hx ⟨ok.1,unchanged lo hi hp.le (rec_bound nl _) (a.pos _) (a.pos _) ok.2 away⟩

end BabaiDiameter.LogLog.Packing.Balance
