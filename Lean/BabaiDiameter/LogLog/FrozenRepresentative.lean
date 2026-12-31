import BabaiDiameter.LogLog.ShiftSpaceOrbitWords
import BabaiDiameter.LogLog.ShiftSpaceOrbitExceptional

/-! Positive and negative generator steps give short representatives for a
finite quotient of a free group. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen
variable {I B : Type} [DecidableEq I] [Group B] {β : FreeGroup I →* B}

def layer (β : FreeGroup I →* B) (n : ℕ) : Set B :=
  {b | ∃ u, β u = b ∧ u.norm ≤ n}

theorem cover {n : ℕ} (stable : layer β (n+1) ⊆ layer β n) (u : FreeGroup I) :
    β u ∈ layer β n := by
  have step (s : FreeGroup I) (len : s.norm ≤ 1) (b : B) (hb : b ∈ layer β n) :
      b * β s ∈ layer β n := by
    obtain ⟨v,rfl,hv⟩ := hb
    exact stable ⟨v*s,map_mul β v s,(FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add hv len)⟩
  have reach (v : FreeGroup I) : ∀ b ∈ layer β n, b * β v ∈ layer β n := by
    induction v using FreeGroup.induction_on with
    | one => simp
    | of i => exact step _ (FreeGroup.norm_of i).le
    | inv_of i _ => exact step _ (by simp)
    | mul x y hx hy =>
      intro b hb
      rw [map_mul,← mul_assoc]
      exact hy _ (hx b hb)
  simpa using reach u 1 ⟨1,map_one β,by simp⟩

theorem representative [Finite B] (β : FreeGroup I →* B) (g : FreeGroup I) :
    ∃ u, β u = β g ∧ u.norm ≤ Nat.card B := by
  have step : ∃ n ≤ Nat.card B, layer β (n+1) ⊆ layer β n := by
    by_contra! bad
    have growth (n : ℕ) (le : n ≤ Nat.card B + 1) : n ≤ (layer β n).ncard := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have inc : layer β n ⊆ layer β (n+1) := by
          rintro _ ⟨u,rfl,hu⟩
          exact ⟨u,rfl,hu.trans (Nat.le_succ _)⟩
        have lt : layer β n ⊂ layer β (n+1) := ⟨inc,bad n (by omega)⟩
        exact (ih (by omega)).trans_lt (Set.ncard_lt_ncard lt)
    exact Nat.not_succ_le_self _ ((growth _ le_rfl).trans (Set.ncard_le_card _))
  obtain ⟨n,le,eq⟩ := step
  obtain ⟨u,e,hu⟩ := cover eq g
  exact ⟨u,e,hu.trans le⟩

theorem pair_word {C : Type} [Group C] [Finite B] [Finite C]
    (β : FreeGroup I →* B) (γ : FreeGroup I →* C) {Z : ℕ}
    (bb : Nat.card B ^ 100 ≤ Z) (bc : Nat.card C ^ 100 ≤ Z)
    (pair : Function.Surjective (fun u : FreeGroup I => (β u,γ u))) (s : FreeGroup I) :
    ∃ u, u.norm ≤ Z^2 ∧ β u = 1 ∧ γ u = γ s := by
  obtain ⟨v,e⟩ := pair (1,γ s)
  obtain ⟨u,eq,short⟩ := representative (β.prod γ) v
  have both := eq.trans e
  refine ⟨u,?_,congrArg Prod.fst both,congrArg Prod.snd both⟩
  rw [Nat.card_prod] at short
  rw [pow_two]
  exact short.trans (Nat.mul_le_mul ((Nat.le_self_pow (by decide) _).trans bb)
    ((Nat.le_self_pow (by decide) _).trans bc))

end BabaiDiameter.LogLog.Frozen
