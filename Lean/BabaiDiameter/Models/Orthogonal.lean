import BabaiDiameter.Stated.Orthogonal
import BabaiDiameter.Orders.Density

/-! The covering criterion for the three orthogonal models at large rank. -/
set_option autoImplicit false
namespace BabaiDiameter.Models
open Assembly Stated Orders CFSG.Open
variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G] {n p f : ℕ}
  (na : ¬ IsMulCommutative G)

include na

theorem odd (hi : 49 < n) (model : StatedClassicalModel G .POmegaOdd n p f)
    (size : Size G n (p^f) (exponent n)) : Covered G := by
  obtain ⟨⟨hp,hf,_⟩,K,_,_,hk,⟨e⟩⟩ := model
  apply of_model na e (odd_root (by omega))
  rw [hk,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  exact size.form_density (field hp hf) (by omega) (by omega)

theorem plus (hi : 49 < n) (model : StatedClassicalModel G .POmegaPlus n p f)
    (size : Size G n (p^f) (exponent n)) : Covered G := by
  obtain ⟨⟨hp,hf,_⟩,K,_,_,hk,⟨e⟩⟩ := model
  apply of_model na e (plus_root (by omega))
  rw [hk,Fintype.card_sum,Fintype.card_fin]
  exact size.form_density (field hp hf) (by omega) (by omega)

theorem minus (hi : 49 < n) (model : StatedClassicalModel G .POmegaMinus n p f)
    (size : Size G n (p^f) (exponent n)) : Covered G := by
  obtain ⟨⟨hp,hf,_⟩,K,_,_,hk,b,c,_,⟨e⟩⟩ := model
  apply of_model na e (minus_root (by omega) b c)
  simp only [hk,Fintype.card_sum,Fintype.card_fin]
  exact size.form_density (field hp hf) (by omega) (by omega)

end BabaiDiameter.Models
