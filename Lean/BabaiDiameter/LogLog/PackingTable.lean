import BabaiDiameter.LogLog.PackingTableInvariant

/-! The packing bound for a table whose difference subgroup is small. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

theorem table {s : Scales} (w : World s) {cut : Cutoff s.a.A s.P} {x : Stage s}
    (st : x.Stalled cut s.count) (big : s.bStar ≤ x.base)
    {I : Type} [Fintype I] [DecidableEq I] (U : x.f.Q →* Matrix I I ℂ)
    (uni : ∀ x, U x ∈ unitaryGroup I ℂ)
    (E σ : Matrix I I ℂ) (proj : IsStarProjection E) (state : Quantum.State σ)
    (supp : E*σ=σ) {d δ a : ℝ} (dp : 1 ≤ d) (rank : (E.rank:ℝ) ≤ d)
    (size : Real.log (4*d) ≤ 10*s.W) (lo : 1/s.W^2 ≤ δ) (hi : δ ≤ 1)
    (ap : 0 ≤ a) (fit : a ≤ (s.R:ℝ)^(0.08:ℝ))
    (leak : ∀ z ∈ x.balls.sets (a*(s.R:ℝ)^(0.009:ℝ)),
      ((1-E)*U z*CFC.sqrt σ).frobeniusNorm ≤ 1/(s.R:ℝ))
    (sep : ∀ z ∈ x.balls.sets (a*(s.R:ℝ)^(0.009:ℝ)), z ≠ 1 →
      δ ≤ ((U z-1)*CFC.sqrt σ).frobeniusNorm)
    (S : Finset x.f.Q) (ne : S.Nonempty) (sub : S ⊆ x.balls.sets a)
    (sm : Small s.B (Subgroup.closure (Depth.diff S:Set x.f.Q))) :
    Real.log (S.card:ℝ) ≤ 10^40*d*(1+Real.log (1/δ)) + x.base/s.W^4 := by
  obtain ⟨b⟩ := Tables.rates w
  have mem := sub.trans (x.balls.mono ((Tables.radius fit).trans_eq (pow_one _).symm))
  obtain ⟨D,ds,dn,mass,sol⟩ := w.short_depth st big S ne mem sm
  let H := Subgroup.closure (Depth.diff D:Set x.f.Q)
  let V := (x.balls.dilate ap).restrict H
  obtain ⟨Y,card,yn,ys,pair⟩ := Tables.translate x.balls H ap D dn (ds.trans sub)
    Subgroup.subset_closure
  have test := Tables.short b ap H w st fit
  have close : ∀ z ∈ V.sets (b.T^100),
      ((1-E)*(U.comp H.subtype) z*CFC.sqrt σ).frobeniusNorm ≤ 1/(s.R:ℝ) :=
    fun z hz => leak z (Tables.window b ap H le_rfl hz)
  have move : ∀ z ∈ V.sets (b.T^100), z ≠ 1 →
      δ ≤ (((U.comp H.subtype) z-1)*CFC.sqrt σ).frobeniusNorm :=
    fun z hz nz => sep z (Tables.window b ap H le_rfl hz)
      (fun e => nz (Subtype.ext e))
  refine Tables.account dp lo hi mass ?_
  rw [←card]
  exact Tables.count b V (Tables.inside H sol) test (U.comp H.subtype)
    (fun z => uni z) dp size lo hi E σ proj state supp rank close move Y yn ys pair

end BabaiDiameter.LogLog.Packing
