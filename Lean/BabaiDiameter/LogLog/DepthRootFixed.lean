import BabaiDiameter.LogLog.DepthPlants
import BabaiDiameter.LogLog.DepthCount
import BabaiDiameter.LogLog.DepthBall
import BabaiDiameter.LogLog.DepthExtension

/-! Radius and fixed-point bounds for the roots of planted trees. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Real Subgroup Vtlean.NonVN

theorem root_length {P : ℝ} {j m : ℕ} (large : 10^10 ≤ P)
    (ms : (m:ℝ) ≤ P) (small : (4:ℝ)^j ≤ P) : (1+2*(j:ℝ)*m)*4^j ≤ P^20 := by
  have p : 1 ≤ P := by linarith
  have hj : (j:ℝ) ≤ P := le_trans
    (by exact_mod_cast (Nat.lt_pow_self (n:=j) (a:=4) (by decide)).le : (j:ℝ) ≤ 4^j) small
  have c : 1+2*(j:ℝ)*m ≤ 3*P^2 := by
    linarith only [mul_le_mul hj ms (Nat.cast_nonneg _) (zero_le_one.trans p),
      one_le_pow₀ (n:=2) p]
  apply (mul_le_mul c small (by positivity) (by positivity)).trans
  apply le_trans _ (pow_le_pow_right₀ p (by decide : 4 ≤ 20))
  linarith only [mul_le_mul_of_nonneg_right (by linarith : 3 ≤ P)
    (by positivity : 0 ≤ P^3)]

theorem diff_mono {G : Type} [Group G] [DecidableEq G] {E B : Finset G}
    (sub : E ⊆ B) : diff E ⊆ diff B := by
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_diff.mp hv
  exact mem_diff.mpr ⟨x,sub hx,y,sub hy,rfl⟩

theorem leaf_fixed {G I : Type} (σ : G → Equiv.Perm I) (g : Equiv.Perm I)
    (x y : G) (h : I) (eq : σ x (g⁻¹ h) = σ y (g⁻¹ h)) :
    leaf σ g x y h = h := by
  rw [leaf,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
    ← eq,← Equiv.Perm.mul_apply (σ x)⁻¹ (σ x),inv_mul_cancel,Equiv.Perm.one_apply,
    ← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply]

namespace Image
variable {s : Scales} {G : Type} [Group G] {F : Finset G} {k : ℕ}

theorem log_ball [Finite G] (p : Image s F k) {L : ℝ} (nn : 0 ≤ L) (le : L ≤ (s.P:ℝ)^20)
    (Z : Finset (Equiv.Perm p.I)) (sub : Z ⊆ ball (F.image p.σ) L) :
    log (Z.card:ℝ) ≤ log ((ball F L).card:ℝ) := by
  have lift : Z ⊆ (ball F L).image p.σ := by
    intro z hz
    exact Finset.mem_image.mpr (lift_permutation p.law nn
      (le.trans (pow_le_pow_right₀ s.P1 (by decide))) z (sub hz))
  by_cases empty : Z = ∅
  · rw [empty,Finset.card_empty,Nat.cast_zero,log_zero]
    exact log_nonneg (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨1,Vtlean.NonVN.one_ball _ _⟩))
  exact log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr empty)))
    (Nat.cast_le.mpr ((Finset.card_le_card lift).trans Finset.card_image_le))

theorem root_fixed (p : Image s F k) {a i r t : ℕ}
    (ap : 1 ≤ a) (it : 3*a+Length.total (10*(1+log s.P)^2) ≤ i) (cover : k ≤ a*t)
    (g : Bits (r+i) → Equiv.Perm p.I)
    (mem : ∀ w, g w ∈ closure (↑(F.image p.σ):Set (Equiv.Perm p.I)))
    (x y : Bits (r+i) → G) (hx : ∀ w, x w ∈ F) (hy : ∀ w, y w ∈ F)
    (h : p.I) (q : Bits r)
    (match_ : ∀ b, distance q b < t → ∀ c : Bits i,
      p.σ (x (Fin.append b c)) ((g (Fin.append b c))⁻¹ h) =
      p.σ (y (Fin.append b c)) ((g (Fin.append b c))⁻¹ h)) :
    tree (fun w => leaf p.σ (g w) (x w) (y w)) h = h := by
  let Φ := closure (↑(F.image p.σ):Set (Equiv.Perm p.I))
  have within (w) : leaf p.σ (g w) (x w) (y w) ∈ Φ := by
    have px : p.σ (x w) ∈ Φ := subset_closure (Finset.mem_image_of_mem p.σ (hx w))
    have py : p.σ (y w) ∈ Φ := subset_closure (Finset.mem_image_of_mem p.σ (hy w))
    exact Φ.mul_mem (Φ.mul_mem (Φ.mul_mem (mem w) (Φ.inv_mem px)) py) (Φ.inv_mem (mem w))
  rw [tree_split r i]
  apply Depth.one_ball Φ p.stop (by linarith only [s.P_large] : 10 ≤ (s.P:ℝ))
    (by rw [Nat.card_eq_fintype_card]; exact p.dim) ap it cover h q
  · exact fun _ _ => within _
  · exact fun b hb c => leaf_fixed _ _ _ _ _ (match_ b hb c)

end Image
end BabaiDiameter.LogLog.Depth
