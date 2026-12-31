import BabaiDiameter.LogLog.PackingConjEncode

/-! The small phase error forces equality of the group elements. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real Finset Quantum
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace Conj

variable {G I J : Type} {k d M T : ℝ}

variable [Group G] [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ} {U : G →* Matrix I I ℂ}

theorem diagonal_distance (uni : ∀ x, U x ∈ unitaryGroup I ℂ) (st : State ρ)
    {a b : I → ℂ} {x y : G} (dx : U x = diagonal a) (dy : U y = diagonal b) :
    ((U (y⁻¹*x)-1)*CFC.sqrt ρ).frobeniusNorm^2 =
      (weights st).ex (fun i => ‖a i-b i‖^2) := by
  have iso : (U y)ᴴ*U y = 1 := mem_unitaryGroup_iff'.mp (uni y)
  rw [← frobeniusNorm_isometry_mul iso,← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,
    ← map_mul,← mul_assoc,mul_inv_cancel,one_mul,dx,dy,diagonal_sub,frobeniusNorm_sq,expectation]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [diagonal_mul,norm_mul,mul_pow,← mul_sum]
  have h := RowGeometry.row_square st i
  rw [l2Norm_sq] at h
  simp only [Pi.star_apply,norm_star] at h
  rw [← h,mul_comm]
  rfl

theorem separation (big : 10^30 ≤ k) : 1/k^20 < (1/(4*k^2))^2 := by
  have kp : 1 ≤ k := by linarith
  rw [div_pow,one_pow]
  apply one_div_lt_one_div_of_lt (by positivity)
  rw [mul_pow,← pow_mul,show 20 = 16+2*2 by decide,pow_add]
  have h : (4:ℝ)^2 < k^16 := lt_of_lt_of_le (by linarith only [big]) (le_self_pow₀ kp (by decide))
  exact mul_lt_mul_of_pos_right h (by positivity)

theorem log_factors {C D : Type} [DecidableEq C] [DecidableEq D] (s : Finset G) (hs : s.Nonempty) (c : G → C) (f : G → D)
    (eq : ∀ g ∈ s, ∀ h ∈ s, c g = c h → f g = f h) :
    log ((s.image f).card:ℝ) ≤ log ((s.image c).card:ℝ) := by
  let pick (z : C) := if h : ∃ g ∈ s, c g = z then Classical.choose h else 1
  have bound : (s.image f).card ≤ (s.image c).card := by
    apply card_le_card_of_surjOn (fun z => f (pick z))
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine ⟨c x,mem_image_of_mem c hx,?_⟩
    have e : ∃ g ∈ s, c g = c x := ⟨x,hx,rfl⟩
    dsimp only [pick]
    rw [dite_eq_left e]
    exact eq _ (Classical.choose_spec e).1 _ hx (Classical.choose_spec e).2
  exact Real.log_le_log (by exact_mod_cast card_pos.mpr (hs.image f)) (by exact_mod_cast bound)

theorem identify [Fintype G] (V : BallSystem G) (uni : ∀ x, U x ∈ unitaryGroup I ℂ) (st : State ρ)
    {q m r : ℝ} {n : ℕ} (big : 10^30 ≤ k)
    (sep : ∀ x ∈ V.sets T, x ≠ 1 → 1/(4*k^2) ≤ ((U x-1)*CFC.sqrt ρ).frobeniusNorm)
    (A : Finset G) (len : A ⊆ V.sets q) (qp : 1 ≤ q)
    (bounds : Budget k M T q m r n) (w : I → G → ℂ)
    (diag : ∀ x ∈ stage V M A (n+2), U x = diagonal (fun i => w i x))
    {g h : G} (hg : g ∈ V.sets 2) (hh : h ∈ V.sets 2)
    (agree : ∀ a : A, (weights st).ex (fun i => ‖shift w g i a-shift w h i a‖^2) ≤ 1/k^20) :
    (fun a : A => g⁻¹*a.val*g) = (fun a : A => h⁻¹*a.val*h) := by
  funext a
  have test (x : G) (hx : x ∈ V.sets 2) :
      U (x⁻¹*a.val*x) = diagonal (fun i => shift w x i a) :=
    diag _ (conjugate V M A (V.mono (by linarith only [bounds.mp]) hx)
      (letters V M A (n+1) a.property))
  have reach (x : G) (hx : x ∈ V.sets 2) : x⁻¹*a.val*x ∈ V.sets (2+q+2) :=
    V.mul (by linarith) (by norm_num)
      (V.mul (by norm_num) (zero_le_one.trans qp) (V.inv hx) (len a.property)) hx
  have e := diagonal_distance uni st (test g hg) (test h hh)
  by_contra ne
  have hp := V.mono bounds.compare (V.mul (by linarith) (by linarith)
    (V.inv (reach h hh)) (reach g hg))
  have low := sep _ hp (fun eq => ne (inv_mul_eq_one.mp eq).symm)
  have kp : 1 ≤ k := by linarith
  exact not_lt_of_ge ((pow_le_pow_left₀ (by positivity) low 2).trans (e.le.trans (agree a)))
    (separation big)

end Conj
end BabaiDiameter.LogLog.Packing
