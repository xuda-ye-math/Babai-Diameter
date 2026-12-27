import BabaiDiameter.Stated.Unitary
import BabaiDiameter.Stated.Symplectic
import BabaiDiameter.Orders.Density

/-! The covering criterion for linear, unitary and symplectic groups at large rank. -/
set_option autoImplicit false
namespace BabaiDiameter.Models
open Assembly Stated Orders CFSG.Open
variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G] {n p f : ℕ}
  (na : ¬ IsMulCommutative G)

include na
theorem linear (hi : 49 < n) (model : StatedClassicalModel G .PSL n p f)
    (size : Size G n (p^f) (n*(n-1))) : Covered G := by
  obtain ⟨⟨hp,hf,_⟩,K,_,_,hk,⟨e⟩⟩ := model
  apply of_model na e (linear_root (by omega))
  rw [hk,Fintype.card_fin,← pow_one (p^f)]
  exact size.linear_density (field hp hf) (by omega) (by decide)

theorem unitary (hi : 49 < n) (model : StatedClassicalModel G .PSU n p f)
    (size : Size G n (p^f) (n*(n-1))) : Covered G := by
  obtain ⟨⟨hp,hf,_⟩,K,_,_,hk,⟨e⟩⟩ := model
  apply of_model na e (unitary_root (by omega) (pow_ne_zero _ hp.ne_zero))
  rw [hk,Fintype.card_fin]
  exact size.linear_density (field hp hf) (by omega) (by decide)

theorem symplectic (hi : 49 < n) (model : StatedClassicalModel G .PSp n p f)
    (size : Size G n (p^f) (exponent n)) : Covered G := by
  obtain ⟨⟨hp,hf,_⟩,K,_,_,hk,⟨e⟩⟩ := model
  apply of_model na e (symplectic_root (by omega))
  rw [hk,Fintype.card_sum,Fintype.card_fin]
  exact size.form_density (field hp hf) (by omega) (by omega)

end BabaiDiameter.Models
