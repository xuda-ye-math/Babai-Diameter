import BabaiDiameter.Uniform.Compare
import BabaiDiameter.Uniform.Order
import BabaiDiameter.Uniform.LogSize
import BabaiDiameter.Models.Bounds
import BabaiDiameter.Models.Outer

/-! A single growth inequality gives both required estimates for every classical tag. -/
set_option autoImplicit false
namespace BabaiDiameter.Uniform
open FactorAction Real
variable {G H : Type*} [Group G] [Group H] {C D : ℝ} {b a n f p q d : ℕ}

open CFSG.Open

theorem of_growth {T : Type} [Group T] [Fintype T] {t : StatedLieTag}
    (cl : Models.Classical t) (h : StatedClassicalModel T t n p f)
    (g : Growth T n (p^f)) : Bounds T 2592 7 := by
  refine ⟨classical_outer h.1.1 (Models.size cl h) (Models.outer cl h),?_⟩
  intro d dp m
  have c := compare Nat.card_pos (Orders.field h.1.1 h.1.2.1) (order cl h) (g d dp m)
  norm_num at c ⊢
  exact c

theorem of_middle (hq : 0 < q) (hn : 3 ≤ n)
    (h : ∀ k : ℕ, Sections.Degree G k → q^(n-2) ≤ k^2) : Growth G n q :=
  fun _ _ m => middle_power hq hn (h _ m)

theorem of_square
    (h : ∀ k : ℕ, Sections.Degree G k → q^n ≤ k^2) : Growth G n q := by
  intro d hd m
  have t := h _ m
  exact t.trans ((show (2*d^2)^2 ≤ (2*d)^4 by have := two_power hd; omega).trans
    (Nat.pow_le_pow_right (by positivity) (by decide)))

end BabaiDiameter.Uniform
