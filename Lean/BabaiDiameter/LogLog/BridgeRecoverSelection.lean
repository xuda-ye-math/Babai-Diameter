import BabaiDiameter.LogLog.BridgeTable
import BabaiDiameter.LogLog.RecordsSize

/-! A strict drop chain bounds the number of letters needed to detect every short element. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog

open Real Vtlean.NonVN
open scoped Classical

namespace Recovery
variable {G : Type} [Group G] {A E : Finset G} {M : ℕ}

theorem detect (S : Set G) (chains : ShortChains S M) (short : (ball A 2 : Set G) ⊆ S)
    (small : (E : Set G) ⊆ S)
    (test : ∀ z ∈ ball A 2, (∀ u ∈ E, Commute z u) → z = 1) :
    ∃ T : Finset G, T ⊆ E ∧ T.card < M ∧
      ∀ z ∈ ball A 2, (∀ u ∈ T, Commute z u) → z = 1 := by
  have c : ShortChains ((ball A 2:Set G) ∪ S) M := by
    rwa [Set.union_eq_self_of_subset_left short]
  obtain ⟨T,num,w,h⟩ := OrbitTests.select small c
  exact ⟨T,fun _ ht => w _ ht,num,fun z hz e => test z hz (h z hz e)⟩

theorem both {t s : G} (ht : t ∈ A) (hs : s ∈ A) : s⁻¹*t ∈ ball A 2 := by
  have h := subset_ball (S := A) (le_refl (1:ℝ))
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact mem_ball_mul zero_le_one zero_le_one (mem_ball_inv (h hs)) (h ht)

theorem both_rev {t s : G} (ht : t ∈ A) (hs : s ∈ A) : s*t⁻¹ ∈ ball A 2 := by
  have h := subset_ball (S := A) (le_refl (1:ℝ))
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact mem_ball_mul zero_le_one zero_le_one (h hs) (mem_ball_inv (h ht))

theorem same_image {t s x : G} (h : t*x*t⁻¹ = s*x*s⁻¹) : Commute (s⁻¹*t) x := by
  change s⁻¹*t*x = x*(s⁻¹*t)
  calc
    _ = s⁻¹*(t*x*t⁻¹)*t := by group
    _ = s⁻¹*(s*x*s⁻¹)*t := by rw [h]
    _ = _ := by group

omit [Group G] in
theorem count {n k : ℕ} (ne : A.Nonempty) (h : A.card ≤ n^k) :
    log (A.card:ℝ) ≤ k*log (n:ℝ) := by
  have t := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Finset.card_pos.mpr ne)) (Nat.cast_le.mpr h)
  rwa [Nat.cast_pow,log_pow] at t

omit [Group G] in
theorem fill (ne : E.Nonempty) (small : E.card < M) :
    ∃ f : Fin M → ↥E, Function.Surjective f := by
  have : Nonempty ↥E := ne.to_subtype
  obtain ⟨e⟩ : Nonempty (↥E ↪ Fin M) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,Fintype.card_fin]; exact small.le)
  exact ⟨Function.invFun e,Function.invFun_surjective e.injective⟩

end Recovery

end BabaiDiameter.LogLog
