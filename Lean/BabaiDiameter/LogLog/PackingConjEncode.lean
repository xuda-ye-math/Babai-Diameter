import BabaiDiameter.LogLog.PackingConjBudget

/-! Apply the vector and block estimates on the same diagonal alphabet. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real Finset Quantum
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace Conj

variable {G I J : Type} {k d M T : ℝ}

variable [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  {B q m r : ℝ} {n : ℕ} {U : G →* Matrix I I ℂ} {ρ : Matrix I I ℂ}
  {w : I → G → ℂ}

theorem encode (V : BallSystem G) (uni : ∀ x, U x ∈ unitaryGroup I ℂ) (st : State ρ)
    {t : ℕ} (sol : Layers.term (⊤ : Subgroup G) t = ⊥)
    (big : 10^30 ≤ k) (dp : 1 ≤ d) (size : log (4*d) ≤ k^2/10)
    (kb : k^2 ≤ B) (dep : (2:ℝ)^t ≤ B) (huge : B^10000000 ≤ M)
    (rank : (ρ.rank:ℝ) ≤ 2*d)
    (move : ∀ x ∈ V.sets T, (CFC.sqrt ρ*U x-U x*CFC.sqrt ρ).frobeniusNorm ≤ 1/T)
    (tv : ∀ x ∈ V.sets T, (U x*ρ*(U x)ᴴ-ρ).traceNorm ≤ 1/T)
    (A : Finset G) (one : 1 ∈ A) (few : (A.card:ℝ) ≤ k)
    (len : A ⊆ V.sets q) (qp : 1 ≤ q)
    (bounds : Budget k M T q m r n) (unit : ∀ i g, ‖w i g‖ = 1)
    (diag : ∀ x ∈ stage V M A (n+2), U x = diagonal (fun i => w i x)) :
    ∃ (C : Type) (_ : Fintype C) (c : G → C),
      log (((V.sets 2).image c).card:ℝ) ≤ 10^28*(4*d) ∧
      ∀ g ∈ V.sets 2, ∀ h ∈ V.sets 2, c g = c h → ∀ a : A,
        (weights st).ex (fun i => ‖shift w g i a-shift w h i a‖^2) ≤ 1/k^20 := by
  have size' : log (4*d) ≤ m := by linarith only [size,bounds.cover,sq_nonneg k]
  have mp : 1 ≤ m := by linarith only [bounds.big]
  have mv (x : G) (hx : x ∈ stage V M A n) :
      (CFC.sqrt ρ*U x-U x*CFC.sqrt ρ).frobeniusNorm ≤ 1/m^400 := by
    have e := radius V M A (zero_le_one.trans bounds.mp) (zero_le_one.trans qp) len n hx
    exact (move x (V.mono bounds.reach e)).trans bounds.motion
  obtain ⟨j,μ,hj,supp,vec⟩ := vectors U uni ρ st rank size' bounds.big bounds.lower bounds.upper
    (stage V M A) one (fun _ _ => nested V M A (Nat.le_succ _)) mv
  have reach (x : G) (h : x ∈ μ.support ∨ x ∈ A) : x ∈ stage V M A n := by
    rcases h with h|h
    · exact nested V M A hj.le (supp h)
    exact letters V M A n h
  let S := stage V M A (n+1)
  have inc (x : G) (hx : x ∈ μ.support ∨ x ∈ A) : x ∈ S :=
    nested V M A (Nat.le_succ _) (reach x hx)
  have di (x : G) (hx : x ∈ S) := diag x (nested V M A (Nat.le_succ _) hx)
  have motion (x : G) (hx : x ∈ μ.support) :
      (CFC.sqrt ρ*diagonal (fun i => w i x)-diagonal (fun i => w i x)*CFC.sqrt ρ).frobeniusNorm ≤
        1/m^300 := by
    rw [← di x (inc x (Or.inl hx))]
    exact (mv x (reach x (Or.inl hx))).trans (one_div_le_one_div_of_le
      (by positivity) (pow_le_pow_right₀ mp (by decide)))
  obtain ⟨J,ft,τ,W,count,pp,uw,loss⟩ := representatives st μ w unit bounds.big rank size'
    bounds.rp bounds.rs bounds.budget motion
  let D : Compression μ (weights st) w J r := ⟨W,τ,pp,uw,loss⟩
  have s : 1/m^35 ≤ r^3 := by
    refine le_trans ?_ bounds.budget
    exact (one_div_le_one_div_of_le (zero_lt_one.trans_le mp) (le_self_pow₀ mp (by decide))).trans
      (div_le_div_of_nonneg_right (by norm_num) (zero_le_one.trans mp))
  have trans (a : G) (ha : a ∈ A) :
      (orbit μ ρ U - orbit μ ρ (fun x => U (a*x))).frobeniusNorm^2 ≤ r^3 :=
    (vec (fun x => a*x) (fun _ hx => translate V M A ha hx) (Or.inl ⟨a,fun _ => rfl⟩)).trans s
  have action (g : G) (hg : g ∈ V.sets (2*M)) :
      (orbit μ ρ U - orbit μ ρ (fun x => U (g⁻¹*x*g))).frobeniusNorm^2 ≤ r^3 :=
    (vec (fun x => g⁻¹*x*g) (fun _ hx => conjugate V M A hg hx)
      (Or.inr ⟨g,(move g (V.mono bounds.small hg)).trans bounds.motion,fun _ => rfl⟩)).trans s
  obtain ⟨O⟩ := observe st bounds.rp V A S unit uni inc
    (fun _ hg x hx => conjugate V M A hg (reach x hx)) di
    (fun _ hg _ hx => diag _ (conjugate V M A hg hx))
    (fun g hg => (tv g (V.mono bounds.small hg)).trans bounds.variation) trans action
  exact records O D sol big dp count size kb dep huge few bounds.mp bounds.rp bounds.short
    bounds.loss bounds.close

end Conj
end BabaiDiameter.LogLog.Packing
