import BabaiDiameter.LogLog.QuantumScalar

/-! Relative entropy decreases under finite Kraus channels.
The integral representation is proved directly on supported positive pairs,
including singular pairs. Its integrand comes from a finite maximum problem. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum

open Matrix Set MeasureTheory
open scoped ComplexOrder

variable {ι κ J : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype J]
  {A B : Matrix ι ι ℂ}

private theorem finite_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (h : ∀ i, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun u => ∑ i, f i u) volume 0 1 := by
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum Finset.univ (fun i _ => h i)

/-- On the open interval the maximum is attained by a matrix built entrywise
in the two eigenbases. Its integral after subtracting the constant trace and
dividing by the remaining interval length is the relative entropy. -/
theorem representation (ha : A.PosSemidef) (hb : B.PosSemidef) (s : supported A B) :
    ∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 ∧
      (∫ u in (0:ℝ)..1, f u) = rel A B ∧
      ∀ u ∈ Ioo (0:ℝ) 1, IsGreatest (Set.range (test u A B)) ((trace A).re + (1-u) * f u) := by
  let U := ha.isHermitian.eigenvectors
  let V := hb.isHermitian.eigenvectors
  let a := ha.isHermitian.eigenvalues
  let b := hb.isHermitian.eigenvalues
  have da : A.IsDiagonalization U a := ha.isHermitian.isDiagonalization
  have db : B.IsDiagonalization V b := hb.isHermitian.isDiagonalization
  have ap := da.posSemidef_iff.mp ha
  have bp := db.posSemidef_iff.mp hb
  let e := fun i j => entry (a i) (b j) ((Vᴴ * U) j i)
  let row := fun i u => ∑ j, e i j u
  have val (i j) := entry_integral (ap i) (bp j) (supported_entry da db s i j)
  have one (i j) : IntervalIntegrable (e i j) volume 0 1 := (val i j).1
  have two (i) : IntervalIntegrable (row i) volume 0 1 := finite_sum (one i)
  refine ⟨fun u => ∑ i, row i u,finite_sum two,?_,?_⟩
  · rw [intervalIntegral.integral_finsetSum (fun i _ => two i),trace_rel da db]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold row
    rw [intervalIntegral.integral_finsetSum (fun j _ => one i j)]
    exact Finset.sum_congr rfl fun j _ => (val i j).2
  · intro u hu
    rw [trace_weights da db]
    unfold row e
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine ⟨?_,?_⟩
    · let D : Matrix ι ι ℂ := Matrix.of fun j i =>
        winner u (a i) (b j) ((Vᴴ * U) j i)
      have eq : Vᴴ * (V * D * Uᴴ) * U = D := by
        rw [Matrix.mul_assoc V,← Matrix.mul_assoc Vᴴ,db.conjTranspose_mul_self,
          Matrix.one_mul,Matrix.mul_assoc,da.conjTranspose_mul_self,Matrix.mul_one]
      refine ⟨V * D * Uᴴ,?_⟩
      rw [test_expansion da db,eq]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        piece_winner (ap i) (bp j) hu _
    · rintro _ ⟨Y,rfl⟩
      rw [test_expansion da db]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        piece_le (ap i) (bp j) hu _ _

/-- Data processing with explicit support preservation. -/
theorem processing (ha : A.PosSemidef) (hb : B.PosSemidef) (hs : supported A B)
    (K : J → Matrix κ ι ℂ) (hk : ∑ j, (K j)ᴴ * K j = 1) :
    supported (channel K A) (channel K B) ∧
    rel (channel K A) (channel K B) ≤ rel A B := by
  have sc := supported.channel K hb hs
  refine ⟨sc,?_⟩
  obtain ⟨f,fi,fv,fm⟩ := representation ha hb hs
  obtain ⟨g,gi,gv,gm⟩ := representation (channel_pos K ha) (channel_pos K hb) sc
  rw [← gv,← fv]
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one gi fi
  intro u hu
  obtain ⟨Y,opt⟩ := (gm u hu).1
  have comp := (test_le K hk ha hb (Ioo_subset_Icc_self hu) Y).trans
    ((fm u hu).2 (Set.mem_range_self _))
  rw [opt, trace_channel K hk] at comp
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr hu.2)).mp (le_of_add_le_add_left comp)

end BabaiDiameter.LogLog.Quantum
