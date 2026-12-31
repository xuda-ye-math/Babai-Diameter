import BabaiDiameter.LogLog.ShiftSpaceFixedPeak

/-! Restrict the complex action to the image of the integral projection. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Fixed.Peak

variable {M I : Type} [AddCommGroup M] [DecidableEq I] {d : Data M I} {k : ℕ}
  {C : Model d k} (h : Peak C)

noncomputable abbrev Jc := Cyclo.complexify k h.J
noncomputable abbrev space := LinearMap.range h.Jc

theorem stable (g : FreeGroup I) : ∀ x ∈ h.space, complexShift C.T g x ∈ h.space := by
  rintro _ ⟨x, rfl⟩
  exact ⟨complexShift C.T g x, LinearMap.congr_fun ((h.comm g).map (Cyclo.complexify k)).eq.symm x⟩

noncomputable def R : FreeGroup I →* Module.End ℂ h.space where
  toFun g := (complexShift C.T g).restrict (h.stable g)
  map_one' := by
    refine LinearMap.ext fun y => Subtype.ext ?_
    change complexShift C.T 1 y.val = y.val
    rw [map_one, one_apply_eq_self]
  map_mul' g u := by
    refine LinearMap.ext fun y => Subtype.ext ?_
    change complexShift C.T (g * u) y.val = complexShift C.T g (complexShift C.T u y.val)
    rw [map_mul, mul_apply_eq_comp]

theorem val_R (g : FreeGroup I) (y : h.space) :
    (h.R g y).val = complexShift C.T g y.val := rfl

theorem comm_R (g u : FreeGroup I) : Commute (h.R g) (h.R u) :=
  show h.R g * h.R u = h.R u * h.R g from
    LinearMap.ext fun y => Subtype.ext (LinearMap.congr_fun
      ((C.comm g u).map (Cyclo.complexify k)).eq y.val)

theorem law_R (g : FreeGroup I) : h.R g ^ h.n = 1 := by
  rw [← map_pow]
  refine LinearMap.ext fun y => Subtype.ext ?_
  obtain ⟨x, hx⟩ := y.property
  rw [h.val_R, one_apply_eq_self, ← hx, map_pow]
  have hz := congrArg (Cyclo.complexify k) (h.law g)
  rw [map_mul, map_pow] at hz
  exact LinearMap.congr_fun hz x

theorem peak_R : ∃ g z x, IsPrimitiveRoot (z : ℂ) h.n ∧ x ≠ 0 ∧ h.R g x = z • x := by
  obtain ⟨g, z, x, hz, nz, eq⟩ := h.peak
  refine ⟨g, z, h.Jc.rangeRestrict x, hz, ?_, Subtype.ext eq⟩
  exact fun e => nz (Submodule.coe_eq_zero.mpr e)

theorem dim_R : Module.finrank ℂ h.space ≤ 2 * d.Z := by
  apply h.space.finrank_le.trans
  rw [Module.finrank_pi, Fintype.card_fin]
  exact C.dim

theorem sum_R (c : List (FreeGroup I)) (y : h.space) :
    ((c.map h.R).sum y).val = (c.map (complexShift C.T)).sum y.val := by
  induction c with
  | nil => simp
  | cons v c ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, LinearMap.add_apply,
      LinearMap.add_apply, Submodule.coe_add, h.val_R, ih]

end BabaiDiameter.LogLog.Fixed.Peak
