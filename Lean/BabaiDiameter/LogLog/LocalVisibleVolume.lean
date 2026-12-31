import BabaiDiameter.LogLog.LocalDepthShort
import BabaiDiameter.Detection.Residual

/-! Controlling the central layers from the volume of one ball. Short
conjugating words suffice throughout because the same ball contains the
doubling witnesses at every intermediate radius. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.LocalVisible
open Real Subgroup Layers
open scoped commutatorElement
variable {G P : Type} [Group G] [Group P] {V : BallSystem G} {s Y r t : ℝ}

theorem restrict_volume {H : Subgroup G} [Fintype H] (rn : 0 ≤ r) (le : r ≤ t)
    (vol : log ((V.sets t).card:ℝ) ≤ Y) :
    log (((V.restrict H).sets r).card:ℝ) ≤ Y := by
  have sub : ((V.restrict H).sets r).card ≤ (V.sets t).card :=
    Finset.card_le_card_of_injOn H.subtype
      (fun _ hx => V.mono le (V.mem_restrict.mp hx)) H.subtype_injective.injOn
  exact (log_le_log (Nat.cast_pos.mpr ((V.restrict H).positive rn)) (Nat.cast_le.mpr sub)).trans vol

theorem image_volume [Finite P] {q : G →* P} {S : Finset G}
    (short : S ⊆ V.sets s) (onto : ∀ z, ∃ x ∈ S, q x = z)
    (sn : 0 ≤ s) (one : 1 ≤ Y) (vol : log ((V.sets (s*Y^50)).card:ℝ) ≤ Y) :
    log (Nat.card P) ≤ Y := by
  let B := V.sets (s*Y^50)
  have sur : Function.Surjective (fun x : B => q x.val) := by
    intro z
    obtain ⟨x,hx,eq⟩ := onto z
    exact ⟨⟨x,V.mono (le_mul_of_one_le_right sn (one_le_pow₀ one)) (short hx)⟩,eq⟩
  have le := Nat.card_le_card_of_surjective _ sur
  rw [Nat.card_eq_fintype_card (α:=B),Fintype.card_coe] at le
  exact (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr le)).trans vol

theorem small (sn : 0 ≤ s) (large : 16 ≤ Y) (vol : log ((V.sets (s*Y^50)).card:ℝ) ≤ Y) :
    LocalDepth.Small V ⌈2*Y⌉₊ (s*Y^40) := by
  have one : 1 ≤ Y := by linarith
  have k : (⌈2*Y⌉₊:ℝ) ≤ Y^2 := by
    nlinarith only [Nat.ceil_lt_add_one (show 0 ≤ 2*Y by linarith),large]
  have room : (⌈2*Y⌉₊:ℝ) * (s*Y^40) ≤ s*Y^50 := by
    refine (mul_le_mul_of_nonneg_right k (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ one (by decide : 42 ≤ 50)) sn]
  have rn : 0 ≤ (⌈2*Y⌉₊:ℝ) * (s*Y^40) := by positivity
  have h := (log_le_log (Nat.cast_pos.mpr (V.positive rn))
    (Nat.cast_le.mpr (Finset.card_le_card (V.mono room)))).trans vol
  have lt : Y < (⌈2*Y⌉₊:ℝ) * log 2 := by
    linarith only [large,Nat.le_ceil (2*Y),mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (Nat.cast_nonneg (α:=ℝ) ⌈2*Y⌉₊)]
  unfold LocalDepth.Small
  rw [← Nat.cast_lt (α:=ℝ),Nat.cast_pow,Nat.cast_ofNat,
    ← log_lt_log_iff (Nat.cast_pos.mpr (V.positive rn)) (by positivity),log_pow]
  exact h.trans_lt lt

theorem normal_words {W : Subgroup G} [W.Normal]
    (sn : 0 ≤ s) (large : 16 ≤ Y) (bound : LocalDepth.Small V ⌈2*Y⌉₊ (s*Y^40))
    (gen : Subgroup.closure (V.sets s : Set G) = ⊤)
    (start : Controlled V (overhead s Y + s*Y^30) W)
    {i : ℕ} (cost : (4:ℝ)^i ≤ Y) : Controlled V (s*Y^40) (term W i) := by
  let a := overhead s Y
  let r := a + s*Y^30
  let t (k : ℕ) := 4^k*r + a/3*(4^k-1)
  have an : 0 ≤ a := overhead_nn sn
  have rn : 0 ≤ r := by unfold r; positivity
  have fit (k : ℕ) (ck : (4:ℝ)^k ≤ Y) : t k ≤ s*Y^40 := by
    apply le_trans _ (Length.central_fit large sn ck)
    change 4^k * (a + s*Y^30) + a/3 * (4^k-1) ≤ 4^k * (s*Y^30 + 2*a)
    linarith only [an,mul_nonneg an (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) k)]
  suffices h : Controlled V (t i) (term W i) from h.mono (fit i cost)
  induction i with
  | zero => simpa [t,r,a] using start
  | succ i ih =>
    have ci := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.le_succ i)).trans cost
    have tn : 0 ≤ t i := by
      have b := sub_nonneg.mpr (one_le_pow₀ (n:=i) (by norm_num : (1:ℝ) ≤ 4))
      unfold t
      positivity
    rw [Layers.succ]
    apply (bound.mono (fit _ cost)).next sn tn _ gen (ih ci)
    change a + 4 * t i ≤ t (i+1)
    unfold t
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem capture [Finite G] (q : G →* P) (sn : 0 ≤ s) (large : 16 ≤ Y)
    (vol : log ((V.sets (s*Y^50)).card:ℝ) ≤ Y)
    (gen : Subgroup.closure (V.sets s : Set G) = ⊤)
    {m : ℕ} (endAt : term q.ker m = ⊥) (cost : (4:ℝ)^m ≤ Y) :
    ∃ D : Subgroup G, D.Normal ∧ D ≤ q.ker ∧ Two D ∧
      Controlled V (s*Y^40) D ∧ Detection.Captured V s Y q D := by
  obtain ⟨D,n,d,two,ok,best⟩ :=
    maximal_layer q.ker (Controlled V (s*Y^40)) Controlled.bot (fun _ _ => Controlled.sup)
  refine ⟨D,n,d,two,ok,?_⟩
  intro x hx hq hc
  let W := normalClosure ({x} : Set G)
  have sub : W ≤ q.ker := normalClosure_le_normal (Set.singleton_subset_iff.mpr hq)
  have comm : W ≤ centralizer (D : Set G) :=
    normalClosure_le_normal (Set.singleton_subset_iff.mpr hc)
  have done : term W m = ⊥ := bot_unique ((Layers.mono sub m).trans endAt.le)
  have bound := small sn large vol
  have an := overhead_nn (X:=Y) sn
  have rn : 0 ≤ s*Y^30 := by positivity
  have room : overhead s Y + s*Y^30 ≤ s*Y^40 := by
    have le := Length.central_fit large sn (show (4:ℝ)^0 ≤ Y by linarith)
    linarith only [le,an]
  have short : conjugates (V.sets s) ({x} : Set G) ⌈2*Y⌉₊ ⊆
      (V.sets (overhead s Y + s*Y^30) : Set G) := by
    rintro _ ⟨g,hg,y,hy,rfl⟩
    rw [Set.mem_singleton_iff.mp hy]
    exact V.conjugate (by positivity) rn
      (V.words sn (Nat.cast_nonneg _) (Finset.Subset.refl _) hg) hx
  have start : Controlled V (overhead s Y + s*Y^30) W :=
    ⟨_,(bound.mono room).normal (add_nonneg an rn) gen short,short⟩
  apply best W inferInstance sub comm m done _ (subset_normalClosure (Set.mem_singleton x))
  exact fun i hi => normal_words sn large bound gen start
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hi.le).trans cost)

end BabaiDiameter.LogLog.LocalVisible
