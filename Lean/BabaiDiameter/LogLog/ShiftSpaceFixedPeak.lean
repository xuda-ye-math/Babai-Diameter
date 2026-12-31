import BabaiDiameter.LogLog.ShiftSpaceFixedPolynomial

/-! The integral projection in the shift model, with both coefficient estimates. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Fixed
open ShiftSpace Polynomial
variable {M I : Type} [AddCommGroup M] [DecidableEq I] {d : Data M I} {k : ℕ}

structure Peak (C : Model d k) where
  n : ℕ
  J : Mat k
  F : M →+ M
  pos : 1 ≤ n
  slow : n ^ 100 ≤ d.Z
  nz : J ≠ 0
  read : C.Read (d.Z ^ 77) J F
  bound : C.Bound (d.Z ^ 77) J ((d.D : ℝ) ^ 34 * d.ρ)
  tight : n = 1 → C.Bound (d.Z ^ 77) J d.ρ
  comm : ∀ g, Commute (C.T g) J
  law : ∀ g, (C.T g) ^ n * J = J
  peak : ∃ g z x, IsPrimitiveRoot (z : ℂ) n ∧ Cyclo.complexify k J x ≠ 0 ∧
    complexShift C.T g (Cyclo.complexify k J x) = z • Cyclo.complexify k J x

theorem exists_peak [Nontrivial M] (C : Model d k) : Nonempty (Peak C) := by
  have := C.dimension
  obtain ⟨b, n, P, hb, hn, slow, hp, nz, law, ⟨z, hz, x, hx, eq⟩, general, tight⟩ :=
    short_projection d.low d.largeZ d.slow C.dim C.T C.comm C.bound C.relation
  have eqJ : aeval (complexShift C.T b) P = Cyclo.complexify k (aeval (C.T b) P) :=
    (complex_eval _ _).symm
  rw [eqJ] at nz law hx eq general tight
  refine ⟨⟨n, _, _, hn, d.power_bound slow, ?_, C.poly_read hb hp, ?_, ?_,
    C.poly_comm b P, ?_, b, z, x, hz, hx, eq⟩⟩
  · intro e
    exact nz (by rw [e, map_zero])
  · exact C.transfer hb (fun v x => general v x d.ρ d.pos.le)
  · exact fun one => C.transfer hb (fun v x => tight one v x d.ρ d.pos.le)
  · intro g
    apply complex_injective
    rw [map_mul, map_pow]
    exact law g

namespace Peak
variable {C : Model d k} (h : Peak C)

theorem mark (x : d.X₀) : d.short (h.F x.val) ≤ (d.Z : ℝ) ^ 276 :=
  h.read.short h.bound d.peak_small x

end Peak
end BabaiDiameter.LogLog.Fixed
