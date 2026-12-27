import BabaiDiameter.Foundations.Regular
import BabaiDiameter.Models.Alternative
import BabaiDiameter.Models.Threshold

/-! Instantiate the local-model argument on the regular representation.
A failure produces common witnesses, with no family of separated endpoints
at the required scales. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Vtlean.NonVN
universe u
variable {G : Type u} [Group G] [Fintype G] {k X R : ℝ}
  {S A : Finset G} {v : G → ℝ} {r : ℕ}

noncomputable def windowRank (v : G → ℝ) (k X R : ℝ) : ℕ :=
  rankThreshold (k * log X) (windowVolume v (radiusScale k X) R)

def WindowModel (v : G → ℝ) (k X R : ℝ) : Prop :=
  ModelBelow (dispBall v R) (radiusScale k X) (windowRank v k X R)

theorem WindowModel.unpack (h : WindowModel v k X R) (reg : Regime k X)
    (low : 0 ≤ windowVolume v (radiusScale k X) R)
    (high : windowVolume v (radiusScale k X) R ≤ X) :
    ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ X^2 ∧
      (d:ℝ) ≤ 100001 + 200000 * windowVolume v (radiusScale k X) R / (k * log X) ∧
      ∃ M : G → Matrix (Fin d) (Fin d) ℂ,
        LocalModel (dispBall v R) (1 / radiusScale k X^9) M ∧
        Separated (dispBall v R) (1/20000) M := by
  obtain ⟨d,pos,lt,model⟩ := h
  exact ⟨d,pos,(Nat.cast_le.mpr lt.le).trans (reg.rank_bound low high),
    (Nat.cast_le.mpr lt.le).trans (rankThreshold_upper reg.parameter_positive low),model⟩

variable [DecidableEq G]
noncomputable def regularAction (G : Type u) [Group G] [Fintype G] [DecidableEq G] :
    UnitaryAction G G where
  rep := ⟨⟨UnitaryRep.ofMulAction G G, map_one _⟩, map_mul _⟩
  unitary := (UnitaryRep.ofMulAction G G).mem_unitaryGroup

theorem regularAction_apply (g : G) : (regularAction G).rep g = UnitaryRep.ofMulAction G G g := rfl

structure FailedWindow (k X : ℝ) (S : Finset G) (v : G → ℝ)
    (R : ℝ) (A : Finset G) (r : ℕ) : Prop where
  critical : Critical k X S v
  lower : 1 ≤ R
  upper : R ≤ budgetRadius k X S * exp (-(1000 * (k * log X)))
  aux : Auxiliary (displacementBalls v) S R X A
  rank_min : 100000 ≤ r
  rank_max : (r:ℝ) ≤ X^2
  witnesses : (regularAction G).HasWitnesses (dispBall v R) A k X r
  no_endpoints : ∀ U : BallSystem G, ∀ F : ℝ, 0 < F →
    ¬ ManyEndpoints A U X (radiusScale k X) F r

theorem Critical.window_alternative [IsSimpleGroup G] (h : Critical k X S v)
    (rp : 1 ≤ R) (fit : R ≤ budgetRadius k X S * exp (-(1000 * (k * log X)))) :
    WindowModel v k X R ∨ ∃ (A : Finset G) (r : ℕ), FailedWindow k X S v R A r := by
  have sub : S ⊆ (displacementBalls v).sets 1 := h.first.le
  obtain ⟨B,aux⟩ := auxiliary_exists (displacementBalls v) h.size h.xpos h.optimal.1 sub rp
  rcases (regularAction G).model_or_witnesses aux h.regime h.nonabelian h.size
    (zero_le_one.trans rp) (windowRank v k X R) with model | witnesses
  · exact .inl model
  · have bounds := h.window_volume rp
    exact .inr ⟨B,windowRank v k X R,h,rp,fit,aux,rankThreshold_lower _ _,
      h.regime.rank_bound bounds.1 bounds.2,witnesses,
      fun U _ fp => h.excludes_endpoints rp aux.sub U fp⟩

theorem Critical.two_windows [IsSimpleGroup G] (h : Critical k X S v) :
    (WindowModel v k X (radiusScale k X^40) ∧
      WindowModel v k X (budgetRadius k X S * exp (-(1000 * (k * log X))))) ∨
      ∃ (R : ℝ) (A : Finset G) (r : ℕ), FailedWindow k X S v R A r := by
  have lo := one_le_pow₀ h.radius_exceeds.le (n := 40)
  have hi := h.radii_fit
  rcases h.window_alternative lo hi with small | failure
  · rcases h.window_alternative (lo.trans hi) le_rfl with large | failure
    · exact .inl ⟨small,large⟩
    · exact .inr ⟨_,failure⟩
  · exact .inr ⟨_,failure⟩

theorem FailedWindow.moves [IsSimpleGroup G] (h : FailedWindow k X S v R A r)
    {x : G} (hx : x ≠ 1) {z : G → ℂ} (hz : l2Norm z ≤ l2Norm (complexVector v)/4) :
    ∃ g ∈ ball A (⌈2 * X⌉₊ : ℝ), 3 * budgetRadius k X S / (4 * budgetCap k X) ≤
      l2Norm (((regularAction G).rep (g * x * g⁻¹) - 1) *ᵥ (complexVector v + z)) :=
  h.critical.movement_complex h.aux.admissible.generates hx hz

end BabaiDiameter
