import BabaiDiameter.ClassicalDegree.Maps
import BabaiDiameter.Uniform.Classical
import BabaiDiameter.CrossDegree.Linear

/-! The same special linear subgroup handles the linear and symplectic families in all characteristics. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassicalDegree
open CFSG.Open Matrix BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f : ℕ}

theorem of_sl [Finite K] (hn : 2 ≤ n) (c : Nat.card K = p^f)
    (j : SpecialLinearGroup (Fin n) K →* G) (ker : CrossDegree.DiagonalKernel j) :
    Growth G n (p^f) := by
  rw [← c]
  rcases hn.eq_or_lt with rfl|gt
  · intro d hd m
    exact low_power hd (CrossDegree.linear_two m j ker)
  exact of_middle Nat.card_pos gt (fun _ h => CrossDegree.linear h hn j ker)

theorem transfer {T : Type} [Group T] (e : G ≃* T) {q : ℕ} (h : Growth T n q) :
    Growth G n q := fun _ hd m => h _ hd (m.equiv e.symm)

theorem psl (h : StatedClassicalModel G .PSL n p f) : Growth G n (p^f) := by
  obtain ⟨⟨_,_,hn,_⟩,K,_,_,c,⟨e⟩⟩ := h
  exact transfer e (of_sl hn c special linear_kernel)

theorem psp (h : StatedClassicalModel G .PSp n p f) : Growth G n (p^f) := by
  obtain ⟨⟨_,_,hn,_⟩,K,_,_,c,⟨e⟩⟩ := h
  exact transfer e (of_sl hn c symplectic sp_kernel)

end BabaiDiameter.ClassicalDegree
