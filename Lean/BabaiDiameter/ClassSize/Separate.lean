import BabaiDiameter.RankMetric.Affine
import BabaiDiameter.ClassSize.Build

/-! A far conjugate forces a triple with high minimum rank. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassSize
open Module RankMetric Natural Submodule
variable {H K V G : Type*} [Group H] [Group G] [IsSimpleGroup G]
  [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {ρ : H →* (V ≃ₗ[K] V)} {p : H →* G} {x : H} {R : ℝ}

theorem separate (na : ¬ IsMulCommutative G) (onto : Function.Surjective p)
    (center : p.ker ≤ Subgroup.center H) (rp : 0 < R) (fit : 4*R ≤ finrank K V)
    (far : ∃ g : H, 8*R ≤ rk (twist ρ g (endHom ρ x) - endHom ρ x)) :
    ∃ g : H, ∀ c : K × K × K, c ≠ 0 →
      R ≤ rk (combination (endHom ρ x) (endHom ρ (g*x*g⁻¹)) c) := by
  obtain ⟨h,dist⟩ := far
  have sep := pair_rank fit dist
  suffices out : ∃ g : H, ∀ a b, R ≤ rk (twist ρ g (endHom ρ x) - line (endHom ρ x) a b) by
    obtain ⟨g,hg⟩ := out
    rw [twist_image] at hg
    exact ⟨g,outside sep rp.le hg⟩
  by_contra! no
  choose a b close using no
  have fix (g : H) (hg : g ∈ p.ker) : twist ρ g (endHom ρ x) = endHom ρ x := by
    rw [twist_image,← Subgroup.mem_center_iff.mp (center hg) x,mul_inv_cancel_right]
  obtain ⟨zero,one⟩ := trivial_action sep close rp na onto fix h
  have lo := close h
  rw [zero,one,line,zero_smul,one_smul,zero_add] at lo
  linarith only [lo,dist,rp]

def Far (ρ : H →* (V ≃ₗ[K] V)) (x : H) : Prop :=
  ∃ g : H, (finrank K V:ℝ)/2^24 ≤ rk (twist ρ g (endHom ρ x) - endHom ρ x)

theorem independent [Fintype K] (na : ¬ IsMulCommutative G)
    (onto : Function.Surjective p) (center : p.ker ≤ Subgroup.center H)
    (high : 10^12 ≤ (finrank K V:ℝ)) (far : Far ρ x)
    {m : ℕ} (fit : 3*(m:ℝ)+4 ≤ finrank K V/2^27) :
    ∃ (g : H) (u : Fin m → V), finrank K (triple (ρ x).toLinearMap
      (ρ (g*x*g⁻¹)).toLinearMap (span K (Set.range u))) = 3*m := by
  obtain ⟨h,dist⟩ := far
  obtain ⟨g,hg⟩ := separate (ρ:=ρ) (x:=x) na onto center
    (by linarith only [high] : 0 < (finrank K V:ℝ)/2^27)
    (by linarith only [high]) ⟨h,by linarith only [dist]⟩
  refine ⟨g,build _ _ m (fun c nc => ?_)⟩
  have le := fit.trans (hg c nc)
  unfold rk at le
  exact_mod_cast le

end BabaiDiameter.ClassSize
