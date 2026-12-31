import BabaiDiameter.LogLog.PackingArrayBundle

/-! Combine the records for all positive blocks. Equal labels are used only
where both source elements satisfy the block estimates. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Spectral
open Matrix Real Finset HS Quantum Diagonal
open scoped Classical commutatorElement ComplexOrder MatrixOrder

/-- Encoding on a specified part of the domain, with a total encoder. -/
def Encoded {G : Type} (ok : G → Prop) (cost : ℝ) (close : G → G → Prop) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (c : G → C), log (Fintype.card C) ≤ cost ∧
    ∀ y, ok y → ∀ t, ok t → c y = c t → close y t

variable {G : Type} {Y : Finset G} {cost : ℝ} {ok : G → Prop} {close : G → G → Prop}

theorem Encoded.trivial (cn : 0 ≤ cost) (none : ∀ y, ¬ok y) : Encoded ok cost close := by
  exact ⟨Unit,inferInstance,fun _ => (),by simpa using cn,fun y hy => False.elim (none y hy)⟩

theorem Encoded.of_image (ne : Y.Nonempty) {C : Type} [Fintype C] [DecidableEq C]
    (f : G → C) (sub : ∀ y, ok y → y ∈ Y) (size : log ((Y.image f).card:ℝ) ≤ cost)
    (pass : ∀ y ∈ Y, ∀ t ∈ Y, f y = f t → close y t) :
    Encoded ok cost close := by
  obtain ⟨a,ha⟩ := ne
  let c (y : G) : Y.image f :=
    if h : y ∈ Y then ⟨f y,mem_image_of_mem _ h⟩ else ⟨f a,mem_image_of_mem _ ha⟩
  refine ⟨Y.image f,inferInstance,c,by rwa [Fintype.card_coe],?_⟩
  intro y hy t ht eq
  apply pass _ (sub _ hy) _ (sub _ ht)
  have e := congrArg Subtype.val eq
  simpa only [c,dite_eq_left (sub _ hy),dite_eq_left (sub _ ht)] using e

theorem labels {X C : Type} [Fintype C] [DecidableEq X] (tag : G → X)
    (f : G → C) (pass : ∀ y ∈ Y, ∀ t ∈ Y, f y = f t → tag y = tag t) :
    (Y.image tag).card ≤ Fintype.card C := by
  choose g hg eg using fun a : Y.image tag => mem_image.mp a.property
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun a => f (g a)) (fun a b eq =>
    Subtype.ext ((eg a).symm.trans ((pass _ (hg a) _ (hg b) eq).trans (eg b))))

variable {I J : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
    {V : BallSystem G} {Z : Finset G} {k d T δ : ℝ} {U : G →* Matrix I I ℂ}

namespace Bundle
variable (h : Bundle V Z k d T δ U J)

def w (j : J) : ℝ := (h.W j).frobeniusNorm^2

def omitMass (P : J → Prop) : ℝ :=
  ∑ j, if P j then 0 else h.w j

theorem identify {a b : G} (ha : a ∈ Z) (hb : b ∈ Z)
    {P R : J → Prop} (ep : h.omitMass P ≤ loss k) (er : h.omitMass R ≤ loss k)
    (near : ∀ j, P j → R j → ‖h.ζ j a - h.ζ j b‖ ≤ δ/100) : a = b := by
  have dp := delta_pos h.big h.gap
  by_contra ne
  apply (decode h.big h.gap).not_ge
  refine (h.apart _ ha _ hb ne).trans ?_
  calc
    _ ≤ (∑ j, h.w j)*(δ/100)^2 + 4*(h.omitMass P + h.omitMass R) := by
      unfold omitMass
      rw [Finset.sum_mul,← sum_add_distrib,Finset.mul_sum,← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      change h.w j * ‖h.ζ j a-h.ζ j b‖^2 ≤ _
      have wp : 0 ≤ h.w j := sq_nonneg _
      have m := mul_nonneg wp (sq_nonneg (δ/100))
      have u : ‖h.ζ j a-h.ζ j b‖ ≤ 2 :=
        (norm_sub_le _ _).trans_eq (by rw [h.phase,h.phase]; norm_num)
      have upper := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) u 2) wp
      by_cases p : P j
      · by_cases q : R j
        · rw [ite_eq_left p,ite_eq_left q,add_zero,mul_zero,add_zero]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (near j p q) 2) wp
        rw [ite_eq_left p,ite_eq_right q]
        linarith only [m,upper]
      rw [ite_eq_right p]
      split <;> linarith only [wp,m,upper]
    _ ≤ _ := add_le_add (mul_le_of_le_one_left (sq_nonneg _) h.weight)
      (mul_le_mul_of_nonneg_left (add_le_add ep er) (by norm_num))

theorem pack {P X : Type} [DecidableEq X] (ne : Y.Nonempty)
    (tag : G → X) (f : G → P → G) (inside : ∀ y ∈ Y, ∀ i, f y i ∈ Z)
    (ext : ∀ y t, (∀ i, f y i = f t i) → tag y = tag t)
    (good : J → G → Prop) (miss : ∀ y ∈ Y, h.omitMass (fun j => good j y) ≤ loss k)
    (cn : 0 ≤ cost)
    (code : ∀ j, Encoded (fun y => y ∈ Y ∧ good j y) (cost*(h.Q j).rank)
      (fun y t => ∀ i, ‖h.ζ j (f y i)-h.ζ j (f t i)‖ ≤ δ/100)) :
    log ((Y.image tag).card:ℝ) ≤ cost*(4*d) := by
  unfold Encoded at code
  choose C ft c paid close using code
  let label (y : G) : ∀ j, C j := fun j => c j y
  have eq (y : G) (hy : y ∈ Y) (t : G) (ht : t ∈ Y) (e : label y = label t) :
      tag y = tag t := by
    apply ext
    intro i
    refine h.identify (inside _ hy i) (inside _ ht i) (miss _ hy) (miss _ ht) ?_
    exact fun j p r => close j y ⟨hy,p⟩ t ⟨ht,r⟩ (congrFun e j) i
  have le := log_le_log (Nat.cast_pos.mpr (card_pos.mpr (ne.image tag)) : 0 < (↑(Y.image tag).card:ℝ))
    (Nat.cast_le.mpr (labels tag label eq))
  obtain ⟨y,_⟩ := ne
  have pos (j : J) (_ : j ∈ univ) : (Fintype.card (C j):ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨c j y⟩)).ne'
  rw [Fintype.card_pi,Nat.cast_prod,Real.log_prod pos] at le
  refine le.trans ((sum_le_sum (fun j _ => paid j)).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h.rank cn

end Bundle

end BabaiDiameter.LogLog.Packing.Spectral
