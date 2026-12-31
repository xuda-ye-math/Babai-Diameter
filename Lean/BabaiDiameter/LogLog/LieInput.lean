import BabaiDiameter.LogLog.FrameGeneration
import BabaiDiameter.LogLog.LocalDepth

/-! Both kinds of covers give a faithful linear realization together
with simultaneous escape. No assumption on the size of the coefficient
field is needed for the soluble-section argument. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup

theorem Mark.covered (a : Mark) : Assembly.Covered a.G := by
  obtain ⟨e⟩ := a.model
  let _ : Fintype a.index.Group := Fintype.ofEquiv a.G e.toEquiv
  let _ : IsSimpleGroup a.index.Group := e.symm.isSimpleGroup
  exact Assembly.Covered.transfer e.symm (Models.all a.index (noncomm_image e a.na))

theorem Mark.realization (a : Mark) :
    Escape.Frequent a.G ∧
    ∃ (K : Type) (_ : Field K) (n : ℕ) (_ : NeZero n) (ρ : a.G →* Matrix (Fin n) (Fin n) K),
      n ≤ max (a.X^2) (2^98) ∧ Function.Injective ρ := by
  rcases a.covered with ⟨H,K,V,gh,fk,tk,av,mv,fd,p,r,c⟩|lo
  · let _ : Fintype H := Fintype.ofInjective _ (Natural.injective_matrices c.injective)
    obtain ⟨d,pos,le,σ,inj⟩ := c.faithful
    have e := a.card_le
    rw [Nat.card_eq_fintype_card] at e
    exact ⟨c.hit a.na,K,fk,d,⟨pos.ne'⟩,σ,
      le_max_of_le_left (le.trans (Nat.pow_le_pow_left (Nat.cast_le.mp (c.degree.trans e)) 2)),inj⟩
  · obtain ⟨K,fk,d,p,ρ,le,inj⟩ := lo.linear a.na
    exact ⟨(lo.consequences a.na).1,K,fk,d,p,ρ,le_max_of_le_right le,inj⟩

namespace Scales
variable (s : Scales)

theorem linear :
    ∃ (K : Type) (_ : Field K) (n : ℕ) (_ : NeZero n) (ρ : s.a.G →* Matrix (Fin n) (Fin n) K),
      n ≤ s.P ∧ Function.Injective ρ := by
  obtain ⟨K,fk,n,nz,ρ,le,inj⟩ := s.a.realization.2
  have p : (2:ℝ)^49 ≤ s.a.X := by
    apply le_trans _ s.W_cube.le
    have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^10) s.W_large 3
    linarith
  have h : s.a.X^2 ≤ s.P := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (by positivity) s.XY _).trans
      (s.Y_power (by push_cast; linarith only [s.ℓ_large]))
  have a : 2^49 ≤ s.a.X := by exact_mod_cast p
  exact ⟨K,fk,n,nz,ρ,le.trans (max_le h ((Nat.pow_le_pow_left a 2).trans h)),inj⟩

theorem hits (n : ℕ) :
    Motion.Simultaneous (wordBalls s.a.A) n ((s.P:ℝ)^(2*n)) := by
  obtain ⟨K,_,d,_,ρ,le,inj⟩ := s.linear
  have gen : Subgroup.closure ((wordBalls s.a.A).sets 1 : Set s.a.G) = ⊤ :=
    top_unique (s.a.good.generates.ge.trans
      (Subgroup.closure_mono (Finset.coe_subset.mpr (Vtlean.NonVN.subset_ball le_rfl))))
  apply (Escape.simultaneous ρ inj zero_le_one gen s.a.realization.1 n).mono
  rw [Fintype.card_fin,mul_one,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr le) _) _

theorem section_depth {L J : Type} [Group L] [Group J] [Finite L] [Finite J]
    [Group.IsSolvable J] (i : L →* s.a.G) (inj : Function.Injective i)
    (p : L →* J) (sur : Function.Surjective p) {Z : ℕ} (large : 10^30 ≤ Z) (dim : s.P ≤ 2^Z)
    (V : BallSystem J) {b : ℝ} (bp : 0 < b) (gen : Subgroup.closure (V.sets b : Set J) = ⊤)
    (vol : log ((V.sets (b * (Z:ℝ)^(10^12:ℕ))).card : ℝ) ≤ Z) :
    Subgroup.derivedSeries J ⌈(10^11:ℝ) * log (Z:ℝ)⌉₊ = ⊥ := by
  obtain ⟨K,_,n,_,ρ,le,faith⟩ := s.linear
  exact local_depth_full (ρ.comp i) (faith.comp inj) p sur large (le.trans dim) V bp gen vol

end Scales

theorem Frame.depth {s : Scales} (f : Frame s) (J : Subgroup f.Q) [Group.IsSolvable J]
    {Z : ℕ} (large : 10^30 ≤ Z) (dim : s.P ≤ 2^Z) (V : BallSystem J)
    {b : ℝ} (bp : 0 < b) (gen : Subgroup.closure (V.sets b : Set J) = ⊤)
    (vol : log ((V.sets (b * (Z:ℝ)^(10^12:ℕ))).card : ℝ) ≤ Z) :
    Subgroup.derivedSeries J ⌈(10^11:ℝ) * log (Z:ℝ)⌉₊ = ⊥ := by
  let L := J.comap f.view.q
  apply s.section_depth (f.H.subtype.comp L.subtype)
    (f.H.subtype_injective.comp L.subtype_injective)
    (f.view.q.subgroupComap J) _ large dim V bp gen vol
  intro x
  obtain ⟨y,hy⟩ := f.view.onto x
  exact ⟨⟨y,show f.view.q y ∈ J from hy.symm ▸ x.property⟩,Subtype.ext hy⟩

end BabaiDiameter.LogLog
