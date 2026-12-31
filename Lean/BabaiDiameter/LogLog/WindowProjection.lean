import BabaiDiameter.LogLog.WindowAdvance

/-! A nonzero projection on the regular space that separates the
original table. Its rank depends on the local volume only. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Window
open Matrix Real Vtlean.NonVN
open scoped commutatorElement
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r : ℕ}
variable {U q : ℕ} {v₀ : G → ℝ}

variable [Nontrivial G]

set_option maxRecDepth 8192

theorem projection (reg : Regime k X) (tiny : selectionError k ≤ 1/10^20)
    (intX : ∃ N : ℕ, X = N) (large : 100 ≤ U) (pay : 1000*(U:ℝ)^2 ≤ X)
    (adm : Admissible S) (vol : volume k X S ≤ (U:ℝ))
    (ambient : log (Fintype.card G) ≤ exp X)
    (escape : ∀ x ∈ ball S (radiusScale k X ^ 2000), x ≠ 1 →
      ∃ y ∈ Subgroup.normalClosure ({x} : Set G), y ∉ ball S (radiusScale k X ^ 3000))
    (central : ∀ x ∈ ball S (radiusScale k X ^ 2000), x ≠ 1 →
      ∀ y ∈ ball S (radiusScale k X ^ 2000), y ≠ 1 →
        y ∉ Subgroup.centralizer (Subgroup.normalClosure ({x} : Set G) : Set G)) :
    ∃ E, (regularAction G).AdmissibleProjection S (radiusScale k X) (bound k X S) E ∧
      (regularAction G).Separates S (1/10000) E := by
  by_contra! failure
  have le : (U:ℝ) ≤ X := by
    linarith only [(budget reg pay (Nat.zero_le _)).1,Nat.cast_nonneg (α:=ℝ) U]
  obtain ⟨⟨v,unit,slow,detect⟩,A,inc,aa,size,cover⟩ := initial reg large le adm vol
  have s : Setup k X U S v :=
    ⟨reg,tiny,intX,large,pay,adm,vol,ambient,escape,central,unit,detect⟩
  have short := inc.trans (subset_ball (one_le_pow₀ (n:=1902) s.q1))
  have mv := moves reg large le adm vol aa short central
  have vol' := (s.in_volume short (pow_nonneg (zero_le_one.trans s.q1) 3)
    (pow_le_pow_right₀ s.q1 (by decide))).trans (vol.trans le)
  obtain ⟨x,hx,nx,start⟩ := witness_start reg aa mv S inc cover vol' _ failure
  have slow' (g : G) (hg : g ∈ A) := slow g (inc hg)
  obtain ⟨lo,hi⟩ := ceiling_bounds reg s.room (Nat.zero_le _)
  have base := seed_energy reg aa slow' unit hx ((sq_nonneg _).trans lo) hi
  apply Entry.impossible (s:=s)
  refine ⟨Nat.zero_le _,A,aa,by simpa using size,short,cover,v,?_,seed_mean reg aa slow',
    x,hx,nx,?_,base,base.trans ?_⟩
  · simp [deviation,l2Norm_zero]
  · rwa [Finset.union_eq_left.mpr inc]
  simp only [Nat.cast_zero,mul_zero,exp_zero]
  exact div_le_self zero_le_one (one_le_pow₀ s.q1)

end BabaiDiameter.LogLog.Window
