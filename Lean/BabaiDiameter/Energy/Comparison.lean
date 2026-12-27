import BabaiDiameter.Energy.Constrained

/-! Comparing consecutive witness energies, and the cost of halving a weight. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
open scoped commutatorElement
variable {G : Type*} [Group G] [Fintype G] {v : G → ℝ} {μ : Law G} {x y : G}
  {b c t b' c' t' : ℝ}

theorem pairEnergy_mono (hb : 0 ≤ b) (hc : 0 ≤ c') (ht : 0 ≤ t)
    (bb : b ≤ b') (cc : c' ≤ c) (tt : t ≤ t') :
    pairEnergy v μ x y b c t ≤ pairEnergy v μ x y b' c' t' := by
  obtain ⟨z,hz,eq⟩ := (energy_saddle v μ x y (hb.trans bb) hc (ht.trans tt)).1
  rw [← eq]
  apply ((energy_saddle v μ x y hb (hc.trans cc) ht).2.1 _ (centers_mono cc hz)).trans
  exact add_le_add (energy_mono _ _ _ hb bb _)
    (mul_le_mul tt (energy_mono _ _ _ hb bb _) (energy_nonneg _ _ _ hb _) (ht.trans tt))

theorem singleEnergy_le_pair (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    singleEnergy v μ x b c ≤ pairEnergy v μ x y b c t := by
  obtain ⟨z,hz,eq⟩ := (energy_saddle v μ x y hb hc ht).1
  rw [← eq]
  exact ((single_energy_min _ _ _ hb hc).2 _ hz).trans
    (le_add_of_nonneg_right (mul_nonneg ht (energy_nonneg _ _ _ hb _)))

theorem weight_saving (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) {z : G → ℝ}
    (hz : z ∈ centers v c)
    (minimizes : energy v μ x b z + t * energy v μ y b z = pairEnergy v μ x y b c t) :
    t * energy v μ y b z ≤
      2 * (pairEnergy v μ x y b c t - pairEnergy v μ x y b c (t/2)) := by
  linarith only [minimizes, (energy_saddle v μ x y hb hc (by positivity : 0 ≤ t/2)).2.1 _ hz]

theorem displacement_commutator (v : G → ℝ) (x y : G) :
    displacement v ⁅x,y⁆ ≤ 2 * (displacement v x + displacement v y) := by
  have a := displacement_mul v x y
  have b := displacement_mul v (x*y) x⁻¹
  have c := displacement_mul v (x*y*x⁻¹) y⁻¹
  rw [displacement_inv] at b c
  rw [commutatorElement_def]
  linarith only [a,b,c]

theorem quadratic_commutator (v z : G → ℝ) (x g h : G) :
    quadratic v ⁅x,h*x*h⁻¹⁆ z g ≤ 8 * (quadratic v x z g + quadratic v x z (g*h)) := by
  have eq : g * ⁅x,h*x*h⁻¹⁆ * g⁻¹ = ⁅g*x*g⁻¹,(g*h)*x*(g*h)⁻¹⁆ := by
    simp only [commutatorElement_def]
    group
  unfold quadratic
  rw [eq]
  apply (pow_le_pow_left₀ (l2Norm_nonneg _) (displacement_commutator _ _ _) 2).trans
  nlinarith only [sq_nonneg (displacement (v+z) (g*x*g⁻¹) -
    displacement (v+z) (g*h*x*(g*h)⁻¹))]

theorem energy_commutator (hb : 0 ≤ b) (bb : b ≤ b') (v z : G → ℝ) (x h : G)
    (translate : Dominated (μ.map fun g => g*h) μ (exp (b'-b))) :
    energy v μ ⁅x,h*x*h⁻¹⁆ b z ≤ 16 * energy v μ x b' z := by
  apply cappedMax_le hb
  intro ν dom
  have d : Dominated (ν.map fun g => g*h) μ (exp b') := by
    have a := (dom.map (fun g => g*h)).trans (exp_pos _).le translate
    rwa [← exp_add, add_sub_cancel] at a
  have b₁ := le_cappedMax (hb.trans bb) (dom.mono (exp_le_exp.mpr bb)) (quadratic v x z)
  have b₂ := le_cappedMax (hb.trans bb) d (quadratic v x z)
  rw [Law.ex_map] at b₂
  apply (ν.ex_mono (fun g => quadratic_commutator v z x g h)).trans
  rw [Law.ex_const_mul, Law.ex_add]
  unfold energy
  linarith only [b₁,b₂]

theorem pairEnergy_commutator (hb : 0 ≤ b) (hc : 0 ≤ c') (ht : 0 ≤ t)
    (bb : b ≤ b') (cc : c' ≤ c) (tt : t ≤ 1) (v : G → ℝ) (x h : G)
    (translate : Dominated (μ.map fun g => g*h) μ (exp (b'-b))) :
    pairEnergy v μ ⁅x,h*x*h⁻¹⁆ x b c t ≤ 17 * singleEnergy v μ x b' c' := by
  obtain ⟨z,hz,eq⟩ := (single_energy_min v μ x (hb.trans bb) hc).1
  rw [← eq]
  apply ((energy_saddle _ _ _ _ hb (hc.trans cc) ht).2.1 _ (centers_mono cc hz)).trans
  have first := energy_commutator hb bb v z x h translate
  have next := mul_le_mul tt (energy_mono v μ x hb bb z) (energy_nonneg _ _ _ hb _) zero_le_one
  linarith only [first,next]

end BabaiDiameter
