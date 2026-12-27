import BabaiDiameter.Walk.Variation

/-! The first variation of a constrained minimum and the radial multiplier. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
variable {G : Type*} [Group G] [Fintype G] {μ : Law G} {v z : G → ℝ} {c : ℝ}

structure BallMinimum (μ : Law G) (v : G → ℝ) (c : ℝ) (z : G → ℝ) : Prop where
  mem : z ∈ centers v c
  minimal : ∀ u ∈ centers v c, stepEnergy μ (v+z) ≤ stepEnergy μ (v+u)

theorem ballMinimum_exists (μ : Law G) (v : G → ℝ) (hc : 0 ≤ c) :
    ∃ z, BallMinimum μ v c z := by
  obtain ⟨z,hz,minz⟩ := (centers_compact v hc).exists_isMinOn ⟨0,centers_zero _ hc⟩
    (energy_continuous μ v).continuousOn
  exact ⟨z,hz,fun _ h => minz h⟩

theorem quadratic_variation {D E : ℝ} (hE : 0 ≤ E)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 4*t*D ≤ t^2*E) : D ≤ 0 := by
  by_contra! p
  let t := D / (D+E)
  have tp : 0 < t := div_pos p (by positivity)
  have tl : t ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hE)
  have eq : t * (D+E) = D := div_mul_cancel₀ _ (by positivity)
  linarith only [mul_pos tp p,mul_pos tp (mul_pos tp p),h t tp tl,
    congrArg (t * ·) eq]

theorem BallMinimum.first_variation (H : BallMinimum μ v c z) (symm : SymmetricLaw μ)
    {u : G → ℝ} (hu : u ∈ centers v c) : bias μ (v+z) ⬝ᵥ (u-z) ≤ 0 := by
  apply quadratic_variation (stepEnergy_nonneg μ (u-z))
  intro t tp tl
  have mem := centers_convex v c H.mem hu (sub_nonneg.mpr tl) tp.le (sub_add_cancel _ _)
  have le := H.minimal _ mem
  rw [show v + ((1-t) • z + t • u) = v + z + t • (u-z) by
    simp only [sub_smul,one_smul,smul_sub]; abel,
    energy_change symm (v+z),energy_smul,dotProduct_smul,smul_eq_mul] at le
  linarith only [le]

omit [Group G] in
theorem radial_support {p z : G → ℝ} {r : ℝ} (rp : 0 < r) (hz : l2Norm z ≤ r)
    (supp : ∀ u : G → ℝ, l2Norm u ≤ r → p ⬝ᵥ (u-z) ≤ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (2:ℝ) • p = t • z ∧ (0 < t → l2Norm z = r) := by
  by_cases eq : p = 0
  · exact ⟨0,le_rfl,by simp [eq],by intro h; exact (lt_irrefl _ h).elim⟩
  have pp := l2Norm_pos.mpr eq
  have u := supp ((r / l2Norm p) • p) (by
    rw [l2Norm_real_smul,abs_of_pos (by positivity),div_mul_cancel₀ _ pp.ne'])
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_self_eq_l2Norm_sq,
    sq,← mul_assoc,div_mul_cancel₀ _ pp.ne'] at u
  have lb : r * l2Norm p ≤ p ⬝ᵥ z := sub_nonpos.mp u
  have ub := dotProduct_le_l2Norm_mul p z
  have sat : l2Norm z = r :=
    hz.antisymm (le_of_mul_le_mul_right ((lb.trans ub).trans_eq (mul_comm _ _)) pp)
  have exact_dot : p ⬝ᵥ z = r * l2Norm p :=
    le_antisymm (by rw [sat] at ub; rwa [mul_comm]) lb
  let t := 2*l2Norm p/r
  have tp : 0 < t := by unfold t; positivity
  refine ⟨t,tp.le,?_,fun _ => sat⟩
  apply sub_eq_zero.mp
  apply l2Norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [l2Norm_sub_sq_real,l2Norm_real_smul,l2Norm_real_smul,abs_of_pos tp,
    abs_of_pos (by norm_num : (0:ℝ) < 2),smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,sat,exact_dot]
  unfold t
  field_simp
  ring

theorem BallMinimum.multiplier (H : BallMinimum μ v c z) (symm : SymmetricLaw μ)
    (pos : 0 < c * l2Norm v) :
    ∃ t : ℝ, 0 ≤ t ∧ (2:ℝ) • bias μ (v+z) = t • z ∧
      (0 < t → l2Norm z = c * l2Norm v) :=
  radial_support pos H.mem fun _ hu => H.first_variation symm hu

theorem BallMinimum.cost_change (H : BallMinimum μ v c z) (symm : SymmetricLaw μ)
    {u : G → ℝ} (hu : u ∈ centers v c) :
    stepEnergy μ (u-z) ≤ stepEnergy μ (v+u) - stepEnergy μ (v+z) := by
  have eq := energy_change symm (v+z) (u-z)
  rw [add_assoc,add_sub_cancel] at eq
  linarith only [eq,H.first_variation symm hu]

end BabaiDiameter
