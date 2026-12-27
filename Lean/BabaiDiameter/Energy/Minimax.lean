import BabaiDiameter.Energy.Polytope

/-! A common pair of capped laws for every center, obtained by a saddle point
on the product polytope. This avoids any enumeration of extreme points. -/
set_option autoImplicit false
namespace BabaiDiameter
open Finset Real
variable {α Z : Type*} [Fintype α] [TopologicalSpace Z] [AddCommGroup Z] [Module ℝ Z]
    [IsTopologicalAddGroup Z] [ContinuousSMul ℝ Z]
    {C : Set Z} {μ : Law α} {b t : ℝ} {f g : Z → α → ℝ}

noncomputable def lawPayoff (t : ℝ) (f g : Z → α → ℝ) (z : Z) (p : (α → ℝ) × (α → ℝ)) :=
  (∑ x, p.1 x * f z x) + t * ∑ x, p.2 x * g z x

noncomputable def pairMax (μ : Law α) (b t : ℝ) (f g : Z → α → ℝ) (z : Z) :=
  cappedMax μ b (f z) + t * cappedMax μ b (g z)

noncomputable def minimaxValue (C : Set Z) (μ : Law α) (b t : ℝ) (f g : Z → α → ℝ) :=
  sInf (pairMax μ b t f g '' C)

omit [TopologicalSpace Z] [IsTopologicalAddGroup Z] [ContinuousSMul ℝ Z] in
theorem weighted_convex (cc : Convex ℝ C) (hf : ∀ x, ConvexOn ℝ C (fun z => f z x))
    {p : α → ℝ} (nn : ∀ x, 0 ≤ p x) : ConvexOn ℝ C (fun z => ∑ x, p x * f z x) := by
  refine ⟨cc,?_⟩
  intro z hz w hw a b ha hb eq
  simp only [smul_eq_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have le := (hf x).2 hz hw ha hb eq
  simp only [smul_eq_mul] at le
  exact (mul_le_mul_of_nonneg_left le (nn x)).trans_eq (by ring)

omit [TopologicalSpace Z] [IsTopologicalAddGroup Z] [ContinuousSMul ℝ Z]
    [AddCommGroup Z] [Module ℝ Z] in
theorem payoff_concave (z : Z) (μ : Law α) (b t : ℝ) (f g : Z → α → ℝ) :
    ConcaveOn ℝ (lawPolytope μ b ×ˢ lawPolytope μ b) (lawPayoff t f g z) := by
  have cv := lawPolytope_convex μ b
  refine ⟨cv.prod cv,?_⟩
  intro p _ q _ s r _ _ _
  simp only [lawPayoff,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  exact le_of_eq (by ring)

omit [TopologicalSpace Z] [IsTopologicalAddGroup Z] [ContinuousSMul ℝ Z]
    [AddCommGroup Z] [Module ℝ Z] in
theorem pairMax_eq (μ : Law α) (hb : 0 ≤ b) (f g : Z → α → ℝ) (z : Z) (t : ℝ) :
    ∃ p ∈ lawPolytope μ b ×ˢ lawPolytope μ b, pairMax μ b t f g z = lawPayoff t f g z p := by
  obtain ⟨v,hv,ev,_⟩ := cappedMax_attained μ hb (f z)
  obtain ⟨w,hw,ew,_⟩ := cappedMax_attained μ hb (g z)
  refine ⟨(v.mass,w.mass),⟨mass_mem_iff.mpr hv,mass_mem_iff.mpr hw⟩,?_⟩
  rw [pairMax,← ev,← ew,Law.ex_eq_sum_mass,Law.ex_eq_sum_mass]
  rfl

theorem capped_minimax (μ : Law α) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (ne : C.Nonempty) (cc : Convex ℝ C) (kc : IsCompact C)
    (cf : ∀ x, Continuous (fun z => f z x)) (cg : ∀ x, Continuous (fun z => g z x))
    (vf : ∀ x, ConvexOn ℝ C (fun z => f z x)) (vg : ∀ x, ConvexOn ℝ C (fun z => g z x)) :
    (∃ z ∈ C, pairMax μ b t f g z = minimaxValue C μ b t f g) ∧
    (∀ z ∈ C, minimaxValue C μ b t f g ≤ pairMax μ b t f g z) ∧
    ∃ ν ρ : Law α, Dominated ν μ (exp b) ∧ Dominated ρ μ (exp b) ∧
      ∀ z ∈ C, minimaxValue C μ b t f g ≤ ν.ex (f z) + t * ρ.ex (g z) := by
  have kp := lawPolytope_compact μ b
  have cp := lawPolytope_convex μ b
  have np := lawPolytope_nonempty μ hb
  have cv (p : (α → ℝ) × (α → ℝ)) (hp : p ∈ lawPolytope μ b ×ˢ lawPolytope μ b) :
      ConvexOn ℝ C (fun z => lawPayoff t f g z p) :=
    (weighted_convex cc vf hp.1.1).add ((weighted_convex cc vg hp.2.1).smul ht)
  have cont (p : (α → ℝ) × (α → ℝ)) : Continuous (fun z => lawPayoff t f g z p) := by
    unfold lawPayoff
    exact (continuous_finsetSum _ fun x _ => continuous_const.mul (cf x)).add
      (continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_const.mul (cg x)))
  obtain ⟨z,hz,p,hp,saddle⟩ := Sion.exists_isSaddlePointOn (f := lawPayoff t f g)
    ne cc kc (fun p _ => (cont p).continuousOn.lowerSemicontinuousOn)
    (fun p h => (cv p h).quasiconvexOn) (cp.prod cp) (np.prod np) (kp.prod kp)
    (fun z _ => (show Continuous (lawPayoff t f g z) by unfold lawPayoff; fun_prop).continuousOn.upperSemicontinuousOn)
    (fun z _ => (payoff_concave z μ b t f g).quasiconcaveOn)
  obtain ⟨ν,dν,eν⟩ := law_of_mem hp.1
  obtain ⟨ρ,dρ,eρ⟩ := law_of_mem hp.2
  have lower (w : Z) (hw : w ∈ C) :
      pairMax μ b t f g z ≤ ν.ex (f w) + t * ρ.ex (g w) := by
    obtain ⟨q,hq,eq⟩ := pairMax_eq μ hb f g z t
    rw [eq, Law.ex_eq_sum_mass, Law.ex_eq_sum_mass, eν,eρ]
    exact saddle w hw q hq
  have min (w : Z) (hw : w ∈ C) : pairMax μ b t f g z ≤ pairMax μ b t f g w :=
    (lower w hw).trans (add_le_add (le_cappedMax hb dν _)
      (mul_le_mul_of_nonneg_left (le_cappedMax hb dρ _) ht))
  have eq : minimaxValue C μ b t f g = pairMax μ b t f g z := by
    apply IsLeast.csInf_eq
    refine ⟨⟨z,hz,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact min w hw
  exact ⟨⟨z,hz,eq.symm⟩, fun w hw => eq.trans_le (min w hw),
    ν,ρ,dν,dρ,fun w hw => eq.trans_le (lower w hw)⟩

end BabaiDiameter
