import BabaiDiameter.Retention.Basic

/-! Short representatives of a transitive action by growth of successive orbit balls. -/
set_option autoImplicit false
namespace BabaiDiameter.Retention
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}

open Finset

theorem orbit [MulAction G ι] [MulAction.IsPretransitive G ι] [Finite ι]
    (g : Generating V S s X) (x y : ι) :
    ∃ a ∈ V.sets (Nat.card ι * s), a • x = y := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  let T := fun n : ℕ => (V.sets (n*s)).image fun a => a • x
  have sn := g.pos
  have mono : Monotone T := by
    intro m n mn
    exact image_mono _ (V.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr mn) sn))
  have step (n : ℕ) (a : G) (h : a ∈ V.sets s) (z : ι) (hz : z ∈ T n) :
      a • z ∈ T (n+1) := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨a*b,V.mono ?_ (V.mul sn (by positivity) h hb),mul_smul a b x⟩
    push_cast
    linarith
  have base (n : ℕ) : x ∈ T n :=
    mem_image.mpr ⟨1,V.one (by positivity),one_smul _ _⟩
  have sat (n : ℕ) (eq : T (n+1) ⊆ T n) : y ∈ T n := by
    obtain ⟨a,e⟩ := MulAction.exists_smul_eq G x y
    have k : a ∈ closure (S : Set G) := g.gen.symm ▸ Subgroup.mem_top _
    have stable : ∀ z, a • z ∈ T n ↔ z ∈ T n := by
      clear e
      induction k using Subgroup.closure_induction with
      | mem b h =>
        intro z
        refine ⟨fun hz => ?_,fun hz => eq (step n b (g.short h) z hz)⟩
        simpa only [inv_smul_smul] using eq (step n b⁻¹ (V.inv (g.short h)) _ hz)
      | one => simp
      | mul b c _ _ hb hc => intro z; rw [mul_smul,hb,hc]
      | inv b _ hb => intro z; simpa using (hb (b⁻¹ • z)).symm
    exact e ▸ (stable x).mpr (base n)
  suffices y ∈ T (Nat.card ι) from mem_image.mp this
  by_contra absent
  have count (n : ℕ) (hn : n ≤ Nat.card ι) : n < (T n).card := by
    induction n with
    | zero => exact card_pos.mpr ⟨_,base _⟩
    | succ n ih =>
      have lt : T n ⊂ T (n+1) :=
        ⟨mono (Nat.le_succ _),fun eq => absent (mono (by omega) (sat n eq))⟩
      exact lt_of_le_of_lt (ih (by omega)) (card_lt_card lt)
  have u := card_le_univ (T (Nat.card ι))
  rw [← Nat.card_eq_fintype_card] at u
  exact (Nat.not_lt_of_le u) (count _ le_rfl)

end BabaiDiameter.Retention
