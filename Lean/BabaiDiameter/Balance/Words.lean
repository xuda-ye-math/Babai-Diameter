import BabaiDiameter.Balance.Iteration

/-! Balance a list using actual words, keeping exact products until the last step. -/
set_option autoImplicit false
namespace BabaiDiameter.Balance
open Matrix Finset
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {n : ℕ} {s t ε : ℝ} {M : G → Matrix I I ℂ} {Ω : Finset G}

theorem product_unitary (h : LocalModel Ω ε M)
    (w : List G) (letters : ∀ x ∈ w, x ∈ Ω) :
    (w.map M).prod ∈ unitaryGroup I ℂ := by
  induction w with
  | nil => exact (unitaryGroup I ℂ).one_mem
  | cons a w ih =>
    rw [List.forall_mem_cons] at letters
    rw [List.map_cons,List.prod_cons]
    exact (unitaryGroup I ℂ).mul_mem (h.unitary _ letters.1) (ih letters.2)

theorem words (h : LocalModel Ω ε M) (large : (10:ℝ)^104 ≤ n) (sp : 0 < s)
    {S : Finset G} (sub : S ⊆ Ω) (A : Matrix I I ℂ) (small : A.frobeniusNorm ≤ 2*s) :
    ∃ f : Fin n → List G, (∀ i, (f i).length ≤ 4*n^2 ∧ ∀ x ∈ f i, x ∈ S) ∧
      Balanced (M '' (S : Set G)) (∑ i, rot ((f i).map M).prod A) (n*s/10^50) := by
  have unit : ∀ H ∈ M '' (S : Set G), H ∈ unitaryGroup I ℂ := by
    rintro _ ⟨x,hx,rfl⟩
    exact h.unitary _ (sub hx)
  refine balance large sp _ unit (fun l : List G => rot (l.map M).prod A)
    (fun j l => l.length ≤ j ∧ ∀ x ∈ l, x ∈ S) ?_ ?_ ?_ ?_
  · exact ⟨[],by simp⟩
  · exact fun _ _ hl => ⟨Nat.le_succ_of_le hl.1,hl.2⟩
  · intro j l hl
    rw [rotated (product_unitary h l (fun x hx => sub (hl.2 x hx)))]
    exact small
  · rintro j l hl _ ⟨x,hx,rfl⟩
    refine ⟨x :: l,⟨Nat.succ_le_succ hl.1,List.forall_mem_cons.mpr ⟨hx,hl.2⟩⟩,?_⟩
    rw [List.map_cons,List.prod_cons,rot_mul]

theorem model (V : BallSystem G) (h : LocalModel Ω ε M)
    (large : (10:ℝ)^104 ≤ n) (sp : 0 < s) (tp : 0 ≤ t)
    (dom : V.sets (4*n^2*t) ⊆ Ω) (A : Matrix I I ℂ) (small : A.frobeniusNorm ≤ 2*s) :
    ∃ (g : Fin n → G) (U : Fin n → Matrix I I ℂ),
      (∀ i, g i ∈ V.sets (4*n^2*t) ∧ U i ∈ unitaryGroup I ℂ ∧
        (M (g i) - U i).opNorm ≤ 4*n^2*ε) ∧
      Balanced (M '' (V.sets t : Set G)) (∑ i, rot (U i) A) (n*s/10^50) := by
  have lower : 1 ≤ 4*(n:ℝ)^2 := by nlinarith only [large]
  have sub := (V.mono (le_mul_of_one_le_left tp lower)).trans dom
  obtain ⟨f,hf,bal⟩ := words h large sp sub A small
  refine ⟨fun i => (f i).prod,fun i => ((f i).map M).prod,fun i => ?_,bal⟩
  obtain ⟨len,letters⟩ := hf i
  have le : ((f i).length:ℝ) ≤ 4*n^2 := by exact_mod_cast len
  have bd := V.mono (mul_le_mul_of_nonneg_right le tp)
  refine ⟨bd (V.product tp _ letters),product_unitary h _ (fun x hx => sub (letters _ hx)),?_⟩
  exact (h.ball_error V tp _ letters (bd.trans dom)).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans le) h.nonneg)

end BabaiDiameter.Balance
