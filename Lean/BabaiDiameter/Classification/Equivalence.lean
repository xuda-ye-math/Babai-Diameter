import BabaiDiameter.Classification.Reduction

/-! The same constant works for the indexed family in the forward direction.
In the reverse direction we absorb both the finite list and the alternating estimate
before taking an arbitrary counterexample. -/

set_option autoImplicit false
namespace BabaiDiameter
open Real
universe u v

def DiameterAt (C : ℝ) (G : Type u) [Group G] : Prop :=
  ∀ S : Set G, Subgroup.closure S = ⊤ →
    ((SimpleGraph.mulCayley S).diam : ℝ) ≤
      exp (C * log (scale (Nat.card G) : ℝ) ^ 2)

def IndexedDiameter : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (i : TauCeti.ValidLieTypeIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬ IsMulCommutative i.Group → DiameterAt C i.Group

variable {G : Type u} {H : Type v} [Group G] [Group H]

theorem noncomm_image (e : G ≃* H) (na : ¬ IsMulCommutative G) :
    ¬ IsMulCommutative H := by
  intro comm
  exact na ⟨⟨fun x y => e.injective (by rw [map_mul, map_mul, comm.is_comm.comm])⟩⟩

theorem DiameterAt.pullback [Finite G] [Nontrivial G] [Finite H] [Nontrivial H]
    {C : ℝ} (e : G ≃* H) (h : DiameterAt C H) : DiameterAt C G := by
  intro S gen
  have he := h _ (map_generates e gen)
  rwa [diam_image e gen, ← Nat.card_congr e.toEquiv] at he

theorem indexed_of_diameter (h : QuasipolynomialDiameter.{u}) : IndexedDiameter := by
  obtain ⟨C, hc, h⟩ := h
  refine ⟨C, hc, ?_⟩
  intro i fin simple na
  let e : i.Group ≃* ULift.{u} i.Group := MulEquiv.ulift.symm
  let : IsSimpleGroup (ULift.{u} i.Group) := e.symm.isSimpleGroup
  exact DiameterAt.pullback e (h _ (noncomm_image e na))

theorem ScaleWitness.log_large {k X D : ℝ} (h : ScaleWitness k X D) :
    k^2 * log X^2 < log D := by
  obtain ⟨_, t, rfl, _, _, hi⟩ := h
  convert hi using 1
  ring

theorem diameter_of_indexed (cfsg : TauCeti.ClassificationStatement.{0})
    (h : IndexedDiameter) : QuasipolynomialDiameter.{u} := by
  obtain ⟨C, hc, h⟩ := h
  obtain ⟨b, alt⟩ := alternating_branch_uniform.{u}
  let k := max (max 1 C) (max (b : ℝ) (sporadicMaximum : ℝ))
  have hk : 1 ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have cb : C ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have bb : (b : ℝ) ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have sb : (sporadicMaximum : ℝ) ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  by_contra bad
  obtain ⟨T, grp, fin, simple, na, S, gen, wit⟩ := large_witness_of_failure bad hk
  let X : ℝ := scale (Nat.card T)
  let D := (SimpleGraph.mulCayley S).diam
  have k2 : k ≤ k^2 := by nlinarith
  have high : 1 ≤ log X := hk.trans wit.1.le
  have lower : k * log X < log (D : ℝ) :=
    (mul_le_mul k2 (by nlinarith : log X ≤ log X^2) (by linarith) (sq_nonneg _)).trans_lt
      wit.log_large
  have dp : 0 < (D : ℝ) := by
    by_contra! hd
    rw [le_antisymm hd (Nat.cast_nonneg _), log_zero] at lower
    exact lower.not_ge (mul_nonneg (by linarith) (by linarith))
  rcases nonabelian_cases cfsg T na with ⟨n, hn, ⟨e⟩⟩ | ⟨i, ⟨e⟩⟩ | ⟨j, ⟨e⟩⟩
  · have bound : (D : ℝ) ≤ X^b := by unfold X D; exact_mod_cast alt T n hn e S gen
    have lb := log_le_log dp bound
    rw [log_pow] at lb
    exact lower.not_ge (lb.trans (mul_le_mul_of_nonneg_right bb (by linarith)))
  · let : Finite i.Group := Finite.of_equiv T e.toEquiv
    let : IsSimpleGroup i.Group := e.symm.isSimpleGroup
    have bound : (D : ℝ) ≤ exp (C * log X^2) :=
      (DiameterAt.pullback e (h i (noncomm_image e na))) S gen
    exact wit.log_large.not_ge (((log_le_iff_le_exp dp).mpr bound).trans
      (mul_le_mul_of_nonneg_right (cb.trans k2) (sq_nonneg _)))
  · have dlt : D < Nat.card T := by
      unfold D
      obtain ⟨A, rfl⟩ := S.toFinite.exists_finset_coe
      exact Vtlean.FiniteSimple.diam_lt_order gen
    have size : Nat.card T ≤ sporadicMaximum := by
      rw [Nat.card_congr e.toEquiv]
      exact Finset.le_sup (f := fun i : TauCeti.SporadicName => Nat.card i.Group)
        (Finset.mem_univ j)
    exact lower.not_ge ((log_le_self dp.le).trans
      (((Nat.cast_le.mpr (dlt.le.trans size)).trans sb).trans
        (le_mul_of_one_le_right (by linarith) high)))

theorem diameter_iff_indexed (cfsg : TauCeti.ClassificationStatement.{0}) :
    QuasipolynomialDiameter.{u} ↔ IndexedDiameter :=
  ⟨indexed_of_diameter, diameter_of_indexed cfsg⟩

end BabaiDiameter
