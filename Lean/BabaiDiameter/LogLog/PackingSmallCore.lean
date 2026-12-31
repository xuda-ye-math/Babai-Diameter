import BabaiDiameter.LogLog.PackingSmallWalk
import BabaiDiameter.LogLog.PackingSmallWeight

/-! Count joint restrictions of permutations using a common set of generators,
a common walk and a product weight for the exceptional coordinates. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Real Subgroup Vtlean.NonVN
open scoped Classical

theorem SmallBlocks.core (orbit : OrbitBound) (walk : WalkBound)
    {G κ : Type} [Group G] [Fintype G] [Fintype κ]
    (A : Finset G) (ne : A.Nonempty) {B D : ℝ} (bp : 1000 ≤ B) (dp : 0 < D)
    {t : ℕ} (dep : (2:ℝ)^t ≤ B) (m : κ → ℕ) (pos : ∀ j, 0 < m j)
    (small : ∀ j, (m j:ℝ) ≤ B^3) (sum : (∑ j, (m j:ℝ)) ≤ D)
    (p : ∀ j, G →* Equiv.Perm (Fin (m j)))
    (rel : ∀ g ∈ ball A (B^500), g ∈ Layers.term (⊤ : Subgroup G) t →
      ((Finset.univ.filter fun j => p j g ≠ 1).card:ℝ) ≤ D/B^1000) :
    log ((A.image (fun g j => p j g)).card:ℝ) ≤ 10^22*((∑ j, (m j:ℝ))+D/B) := by
  have bp' : 0 < B := by linarith
  have cost : D/B^30*B^6 ≤ D/B := by
    have lo : B^7 ≤ B^30 := pow_le_pow_right₀ (by linarith) (by decide)
    apply (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left dp.le (by positivity) lo) (pow_nonneg bp'.le 6)).trans
    exact le_of_eq (by field_simp)
  have low : (Fintype.card κ:ℝ) ≤ ∑ j, (m j:ℝ) := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
      Finset.sum_le_sum (s:=Finset.univ)
        (fun j _ => Nat.one_le_cast.mpr (pos j) : ∀ j ∈ Finset.univ, (1:ℝ) ≤ m j)
  have size (j : κ) := perm_bound (pos j) (small j)
  obtain ⟨X,sub,num,cover⟩ := Selection.greedy p A bp dp (low.trans sum) size
  have pay := potential orbit walk A X sub bp dp num dep pos small p rel
  have bound := Records.count (Selection.coordinate p X) _ (ne.image (fun g j => p j g))
    (pow_nonneg bp'.le 6) size (δ:=D/B^30) (by
      intro x hx
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hx
      exact cover g hg)
  unfold Selection.potential at pay
  linarith only [low,bound,pay,cost,div_pos dp bp',Nat.cast_nonneg (α:=ℝ) (Fintype.card κ)]

end BabaiDiameter.LogLog.Packing
