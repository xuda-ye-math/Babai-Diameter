import BabaiDiameter.LogLog.DepthFinish

/-! A single finite walk and its Dirichlet energy on any finite action. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

variable {G Y : Type} [Group G] [MulAction G Y] {H : ℕ}

/-- Successive independent letters appended on the right. -/
def word (σ : Law G) : ℕ → Law G
  | 0 => Law.pure 1
  | k+1 => σ.bind fun x => (word σ k).map fun g => g*x

def cesaro (σ : Law G) (H : ℕ) (hp : 0 < H) : Law G :=
  (unifOn (range H) (nonempty_range_iff.mpr hp.ne')).bind (word σ)

def actMean (μ : Law G) (f : Y → ℝ) (a : Y) := μ.ex fun g => f (g • a)

theorem cesaro_support {σ : Law G} {X : Finset G}
    (sub : σ.support ⊆ ball X 1) (hp : 0 < H) :
    (cesaro σ H hp).support ⊆ ball X (H:ℝ) := by
  have step (k : ℕ) : (word σ k).support ⊆ ball X (k:ℝ) := by
    induction k with
    | zero => simp only [word,Law.support_pure,singleton_subset_iff,one_ball]
    | succ k ih =>
      intro u hu
      rw [word,Law.mem_support_bind] at hu
      obtain ⟨x,hx,hu⟩ := hu
      obtain ⟨g,hg,rfl⟩ := Law.mem_support_map.mp hu
      rw [Nat.cast_succ]
      exact mem_ball_mul (Nat.cast_nonneg _) zero_le_one (ih hg) (sub hx)
  intro u hu
  obtain ⟨k,hk,hg⟩ := Law.mem_support_bind.mp hu
  rw [support_unifOn,mem_range] at hk
  exact ball_mono (Nat.cast_le.mpr hk.le) (step k hg)

private theorem telescope (σ : Law G) (hp : 0 < H) (f : Y → ℝ) (a : Y) :
    actMean (cesaro σ H hp) f a -
      σ.ex (fun x => actMean (cesaro σ H hp) f (x • a)) =
      (f a - actMean (word σ H) f a)/(H:ℝ) := by
  let τ := unifOn (range H) (nonempty_range_iff.mpr hp.ne')
  have shifted : σ.ex (fun x => actMean (cesaro σ H hp) f (x • a)) =
      τ.ex (fun k => actMean (word σ (k+1)) f a) := by
    simp only [actMean,cesaro,Law.ex_bind,τ]
    rw [Law.ex_comm]
    apply Law.ex_congr
    intro k
    simp only [word,Law.ex_bind,Law.ex_map,mul_smul]
  rw [shifted]
  change τ.ex (fun k => actMean (word σ k) f a) - _ = _
  rw [← Law.ex_sub,ex_unifOn,card_range]
  congr 1
  have h := sum_range_sub (fun k => -actMean (word σ k) f a) H
  simpa only [neg_sub_neg,word,actMean,Law.ex_pure,one_smul] using h

variable [Fintype Y]

private theorem gradient_sum (σ : Law G) (v : Y → ℝ) :
    σ.ex (fun x => ∑ y, (v y-v (x • y))^2) =
      ∑ y, 2*v y*(v y-σ.ex fun x => v (x • y)) := by
  have shift (x : G) : (∑ y, v (x • y)^2) = ∑ y, v y^2 :=
    Equiv.sum_comp (MulAction.toPerm x) (fun y => v y^2)
  have eq (x : G) : (∑ y, (v y-v (x • y))^2) = ∑ y, 2*v y*(v y-v (x • y)) := by
    simp only [_root_.sub_sq,mul_sub,sum_add_distrib,sum_sub_distrib,shift]
    rw [sub_add_eq_add_sub,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  simp only [eq,Law.ex_sum,Law.ex_const_mul,Law.ex_sub,Law.ex_const]

private theorem energy (σ : Law G) (hp : 0 < H) (f : Y → ℝ)
    (lo : ∀ a, 0 ≤ f a) (hi : ∀ a, f a ≤ 1) :
    let v := actMean (cesaro σ H hp) f
    σ.ex (fun x => ∑ y, (v y-v (x • y))^2) ≤ (Fintype.card Y:ℝ)*(2/H) := by
  intro v
  rw [gradient_sum]
  have bound (y : Y) : 2*v y*(v y-σ.ex fun x => v (x • y)) ≤ 2/H := by
    have vn : 0 ≤ v y := Law.ex_nonneg _ _ fun _ => lo _
    have vu : v y ≤ 1 := Law.ex_le_const _ fun _ => hi _
    have ex : 0 ≤ actMean (word σ H) f y := Law.ex_nonneg _ _ fun _ => lo _
    have eq : v y - σ.ex (fun x => v (x • y)) =
        (f y - actMean (word σ H) f y)/(H:ℝ) := telescope σ hp f y
    rw [eq,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    nlinarith only [vn,vu,ex,hi y]
  exact (sum_le_card_nsmul _ _ _ (fun i _ => bound i)).trans_eq (by rw [card_univ,nsmul_eq_mul])

theorem edge_energy {S : Finset G} (ne : S.Nonempty) (hp : 0 < H)
    (f : Y → ℝ) (lo : ∀ a, 0 ≤ f a) (hi : ∀ a, f a ≤ 1) (x : G) (hx : x ∈ S)
    (a : Y) :
    let v := actMean (cesaro (unifOn S ne) H hp) f
    (v a-v (x • a))^2 ≤ (Fintype.card Y:ℝ)*(2/H)*S.card := by
  intro v
  have h := energy (unifOn S ne) hp f lo hi
  dsimp only at h
  rw [ex_unifOn,div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ne))] at h
  apply le_trans _ h
  exact (single_le_sum (f := fun b => (v b-v (x • b))^2) (fun _ _ => sq_nonneg _)
    (mem_univ a)).trans (single_le_sum (f := fun g => ∑ b, (v b-v (g • b))^2)
      (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) hx)

end BabaiDiameter.LogLog.Packing
