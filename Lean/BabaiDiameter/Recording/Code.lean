import BabaiDiameter.Recording.Weight

/-! An observation and the optional symbols at marked edges encode the entire input. -/
set_option autoImplicit false
namespace BabaiDiameter.Recording
open Finset Vtlean.NonVN Real
variable {A E B : Type*} [Fintype A] [Fintype E] [Fintype B] [Nonempty A]

noncomputable def note (m : (E → A) → E → Prop) (x : E → A) (i : E) : Option A := by
  classical exact if m x i then some (x i) else none

noncomputable def count (m : (E → A) → E → Prop) (x : E → A) : ℝ := by
  classical exact ((univ.filter (m x)).card:ℝ)

variable (f : (E → A) → B) (m : (E → A) → E → Prop)

noncomputable def code (x : E → A) := (f x,note m x)

omit [Fintype A] [Fintype E] [Fintype B] [Nonempty A] in
theorem injective (recover : ∀ x y, f x = f y → ∀ i, ¬ m x i → ¬ m y i → x i = y i) :
    Function.Injective (code f m) := by
  intro x y eq
  have a := congrArg Prod.fst eq
  have b : note m x = note m y := congrArg Prod.snd eq
  funext i
  have c := congrFun b i
  by_cases mx : m x i <;> by_cases my : m y i <;> simp [note,mx,my] at c
  · exact c
  · exact recover x y a i mx my

omit [Fintype B] in
theorem log_cost (x : E → A) :
    log (cost (code f m x)) = count m x * (-log (Fintype.card A)) := by
  classical
  unfold cost
  rw [log_prod (fun _ _ => (positive _).ne')]
  have eq (i : E) : log (symbol ((code f m x).2 i)) =
      if m x i then -log (Fintype.card A) else 0 := by
    by_cases h : m x i <;> simp [code,note,h,symbol,log_inv]
  simp only [eq,← sum_filter,sum_const,nsmul_eq_mul,count]


end BabaiDiameter.Recording
