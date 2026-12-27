import BabaiDiameter.Balance.Descent

/-! Simultaneous approximate invariance with a prescribed list size. -/
set_option autoImplicit false
namespace BabaiDiameter.Balance
open Matrix Finset
variable {I α : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {s : ℝ}

def Balanced (T : Set (Matrix I I ℂ)) (B : Matrix I I ℂ) (e : ℝ) : Prop :=
  ∀ H ∈ T, (H*B-B*H).frobeniusNorm ≤ e

theorem balance (large : (10:ℝ)^104 ≤ n) (sp : 0 < s)
    (T : Set (Matrix I I ℂ)) (unit : ∀ H ∈ T, H ∈ unitaryGroup I ℂ)
    (v : α → Matrix I I ℂ) (R : ℕ → α → Prop)
    (init : ∃ a, R 0 a) (keep : ∀ j a, R j a → R (j+1) a)
    (bound : ∀ j a, R j a → (v a).frobeniusNorm ≤ 2*s)
    (move : ∀ j a, R j a → ∀ H ∈ T, ∃ b, R (j+1) b ∧ v b = rot H (v a)) :
    ∃ f : Fin n → α, (∀ i, R (4*n^2) (f i)) ∧
      Balanced T (∑ i, v (f i)) (n*s/10^50) := by
  have inc {j k : ℕ} (h : j ≤ k) {a} (ha : R j a) : R k a := by
    induction h with
    | refl => exact ha
    | step h ih => exact keep _ _ ih
  by_contra miss
  have chain : ∀ j ≤ 4*n^2+1, ∃ f : Fin n → α, (∀ i, R j (f i)) ∧
      (∑ i, v (f i)).frobeniusNorm^2 + j*s^2 ≤ (2*n*s)^2 := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨a,ha⟩ := init
      refine ⟨fun _ => a,fun _ => ha,?_⟩
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact pow_le_pow_left₀ (frobeniusNorm_nonneg _)
        (sum_bound _ (fun _ => bound 0 a ha)) 2
    | succ j ih =>
      intro hj
      have le : j ≤ 4*n^2 := Nat.le_of_succ_le_succ hj
      obtain ⟨f,hf,hb⟩ := ih (Nat.le_of_succ_le hj)
      have no : ¬ Balanced T (∑ i, v (f i)) (n*s/10^50) :=
        fun ok => miss ⟨f,fun i => inc le (hf i),ok⟩
      unfold Balanced at no
      push Not at no
      obtain ⟨H,hH,bad⟩ := no
      obtain ⟨i,drop⟩ := descend large sp.le (unit _ hH) v f (fun i => bound _ _ (hf i)) bad
      obtain ⟨b,rb,eq⟩ := move _ _ (hf i) _ hH
      refine ⟨Function.update f i b,?_,?_⟩
      · intro l
        by_cases h : l = i
        · subst l
          rwa [Function.update_self]
        · rw [Function.update_of_ne h]
          exact keep _ _ (hf l)
      · rw [Nat.cast_succ]
        linarith only [hb,drop b eq]
  obtain ⟨f,_,absurd⟩ := chain _ le_rfl
  push_cast at absurd
  linarith only [absurd,sq_nonneg (∑ i, v (f i)).frobeniusNorm,sq_pos_of_pos sp]

end BabaiDiameter.Balance
