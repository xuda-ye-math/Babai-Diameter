import BabaiDiameter.LogLog.SparseWords
import BabaiDiameter.LogLog.SparseBudget

/-! Testing a soluble normal subgroup. At each step the next commutator
is nontrivial, and the conjugators of every leaf stay inside one short ball. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical commutatorElement

namespace Sparse
variable {s : Scales} {G : Type} [Group G]
  {V : BallSystem G} {A : Finset G} {m : ℕ}

structure Setup (s : Scales) (V : BallSystem G) (A : Finset G) (m : ℕ) : Prop where
  large : 10^600 ≤ s.q
  gen : Generating V A ((s.P:ℝ)^10) s.a.Y
  mp : 1 ≤ m
  ml : (m:ℝ) ≤ 10^501*s.W
  ex : ∀ J : Subgroup G, J.Normal →
      ((Small s.B J ∧ Controlled V ((s.P:ℝ)^30) J) ∨
        (∀ x ∈ J, x ∈ V.sets ((s.P:ℝ)^30))) → J = ⊥
  orb : ∀ (S : Finset G) (x : G), S ⊆ V.sets ((s.P:ℝ)^60) → x ∈ V.sets ((s.P:ℝ)^60) →
      ∃ F : Finset G, F ⊆ ball S (m:ℝ) ∧ F.card < m ∧
        ∀ y ∈ V.sets ((s.P:ℝ)^60), (∀ g ∈ F, Commute y (g*x*g⁻¹)) →
          ∀ g ∈ Subgroup.closure (S:Set G), Commute y (g*x*g⁻¹)
  reduced : ∀ J : Subgroup G, Small s.B J → Controlled V ((s.P:ℝ)^35) J →
    ∃ R : Subgroup J, ∃ _ : R.Normal, Group.IsSolvable R ∧ Socle.Reduced (J ⧸ R) ∧
      log (Nat.card (J ⧸ R)) ≤ s.ℓ^10*s.W^2

variable {w x z : G}

theorem commute_subgroup (J : Subgroup G) (hw : w ∈ J)
    (all : ∀ g ∈ J, Commute w (g*w*g⁻¹)) :
    ∃ B : Subgroup G, Group.IsSolvable B ∧ J ≤ Subgroup.normalizer (B:Set G) ∧ w ∈ B := by
  let y : J := ⟨w,hw⟩
  let N := normalClosure ({y} : Set J)
  have : Group.IsSolvable N :=
    normal_commuting (fun g => Subtype.ext (all g.val g.property).eq)
  exact ⟨N.map J.subtype,Group.isSolvable_of_surjective (J.subtype.subgroupMap_surjective N),
    normal_image N,y,subset_normalClosure (Set.mem_singleton _),rfl⟩

theorem cost_pos (s : Scales) (j i : ℕ) : 0 ≤ cost s j i := by
  unfold cost
  positivity

theorem next_cost {g : G} {j i : ℕ} (hj : 12 ≤ j)
    (sx : x ∈ V.sets (cost s j i)) (sg : g ∈ V.sets ((s.P:ℝ)^12)) :
    ⁅x,g*x*g⁻¹⁆ ∈ V.sets (cost s j (i+1)) := by
  have a := cost_pos s j i
  exact V.mono (cost_step s hj) (V.commutator a (by positivity) sx
    (V.conjugate (by positivity) a sg sx))

namespace Setup

variable (h : Setup s V A m)
include h

theorem test {S : Finset G} (short : S ⊆ V.sets ((s.P:ℝ)^11))
    (sx : x ∈ V.sets ((s.P:ℝ)^20))
    (bad : ¬ ∀ g ∈ Subgroup.closure (S:Set G), Commute x (g*x*g⁻¹)) :
    ∃ g ∈ ball S (m:ℝ), g ∈ V.sets ((s.P:ℝ)^12) ∧ ⁅x,g*x*g⁻¹⁆ ≠ 1 := by
  have a := short.trans (V.mono (pow_le_pow_right₀ s.P1 (by decide : 11 ≤ 60)))
  have b := V.mono (pow_le_pow_right₀ s.P1 (by decide : 20 ≤ 60)) sx
  obtain ⟨F,sub,_,hit⟩ := h.orb S x a b
  have no := mt (hit x b) bad
  push Not at no
  obtain ⟨g,hg,ng⟩ := no
  exact ⟨g,sub hg,V.mono (word_cost h.large h.ml)
    (V.words (by positivity) (Nat.cast_nonneg _) short (sub hg)),
    fun c => ng (commutatorElement_eq_one_iff_mul_comm.mp c)⟩

variable [Finite G]

theorem move (nx : x ≠ 1) (sx : x ∈ V.sets ((s.P:ℝ)^20)) :
    ∃ g ∈ ball A (m:ℝ), g ∈ V.sets ((s.P:ℝ)^12) ∧ ⁅x,g*x*g⁻¹⁆ ≠ 1 := by
  apply h.test (h.gen.short.trans (V.mono (pow_le_pow_right₀ s.P1 (by decide)))) sx
  rw [h.gen.gen]
  intro central
  have : Group.IsSolvable (normalClosure ({x}:Set G)) :=
    normal_commuting (fun g => central _ (mem_top g))
  have ctl := h.gen.closure_cost (by positivity : 0 ≤ (s.P:ℝ)^20)
    (Set.singleton_subset_iff.mpr (show x ∈ (V.sets ((s.P:ℝ)^20):Set G) from sx))
  have bot := h.ex _ inferInstance (.inl ⟨small_solvable s.B _,ctl.mono (closure_cost s)⟩)
  exact nx (Subgroup.mem_bot.mp (bot.le (subset_normalClosure (Set.mem_singleton _))))

theorem radical_run (nw : w ≠ 1) (sw : w ∈ V.sets ((s.P:ℝ)^15)) (J : Subgroup G)
    (init : ∀ g ∈ ball A ((depth s*m:ℕ):ℝ), g*w*g⁻¹ ∈ J)
    (i : ℕ) (hi : i ≤ depth s) :
    ∃ x : G, x ≠ 1 ∧ x ∈ V.sets (cost s 15 i) ∧
      ∀ j, i+j ≤ depth s → ∀ g ∈ ball A ((j*m:ℕ):ℝ), g*x*g⁻¹ ∈ term J i := by
  induction i with
  | zero =>
    refine ⟨w,nw,by simpa [cost] using sw,?_⟩
    intro j hj g hg
    rw [zero_add] at hj
    exact init _ (ball_mono (Nat.cast_le.mpr (Nat.mul_le_mul_right m hj)) hg)
  | succ i ih =>
    have le := Nat.le_of_succ_le hi
    obtain ⟨x,nx,sx,mem⟩ := ih le
    obtain ⟨u,hu,su,bad⟩ := h.move nx (V.mono (cost_fit s le (by decide)) sx)
    refine ⟨_,bad,next_cost (by decide) sx su,?_⟩
    intro j hj g hg
    change (MulAut.conj g).toMonoidHom ⁅x,u*x*u⁻¹⁆ ∈ term J (i+1)
    rw [map_commutatorElement,Layers.succ]
    apply commutator_mem_commutator (mem j (by omega) g hg)
    have hgu : g*u ∈ ball A (((j+1)*m:ℕ):ℝ) := by
      rw [Nat.succ_mul,Nat.cast_add]
      exact mem_ball_mul (Nat.cast_nonneg _) (Nat.cast_nonneg _) hg hu
    simpa only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply,mul_inv_rev,mul_assoc]
      using mem (j+1) (by omega) _ hgu

theorem radical {L B : Subgroup G} [Group.IsSolvable B]
    (norm : L ≤ Subgroup.normalizer (B:Set G)) (hw : w ∈ B)
    (sw : w ∈ V.sets ((s.P:ℝ)^15))
    (all : ∀ g ∈ ball A (2*(radius s:ℝ)), g*w*g⁻¹ ∈ L) : w = 1 := by
  by_contra ne
  let F := ball A (radius s:ℝ)
  let J := span w F
  have : Group.IsSolvable J :=
    collect_soluble (Nat.cast_nonneg _) norm hw all (Finset.Subset.refl F)
  have init (g : G) (hg : g ∈ ball A ((depth s*m:ℕ):ℝ)) : g*w*g⁻¹ ∈ J :=
    generator w (ball_mono (Nat.cast_le.mpr (packet_fit h.large h.ml)) hg)
  obtain ⟨x,nx,_,mem⟩ := h.radical_run ne sw J init _ le_rfl
  have hx := mem 0 (by simp) 1 (one_ball _ _)
  rw [one_mul,inv_one,mul_one,depth,Length.end_subgroup h.gen.size J] at hx
  exact nx (Subgroup.mem_bot.mp hx)

end Setup

end Sparse
end BabaiDiameter.LogLog
