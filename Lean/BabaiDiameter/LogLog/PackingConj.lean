import BabaiDiameter.LogLog.PackingConjIdentify

/-! Counting lists of commuting conjugates by phase records in one basis. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Classical

theorem conjugates {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    (V : BallSystem G) (U : G →* Matrix I I ℂ) (uni : ∀ x, U x ∈ unitaryGroup I ℂ)
    (ρ : Matrix I I ℂ) (st : Quantum.State ρ) {k d B M T q : ℝ} {t : ℕ}
    (sol : Layers.term (⊤ : Subgroup G) t = ⊥)
    (big : 10^30 ≤ k) (dp : 1 ≤ d) (size : log (4*d) ≤ k^2/10)
    (kb : k^2 ≤ B) (dep : (2:ℝ)^t ≤ B)
    (huge : B^10000000 ≤ M) (room : M^100000000 ≤ T)
    (rank : (ρ.rank:ℝ) ≤ 2*d)
    (move : ∀ x ∈ V.sets T, (CFC.sqrt ρ*U x-U x*CFC.sqrt ρ).frobeniusNorm ≤ 1/T)
    (tv : ∀ x ∈ V.sets T, (U x*ρ*(U x)ᴴ-ρ).traceNorm ≤ 1/T)
    (sep : ∀ x ∈ V.sets T, x ≠ 1 → 1/(4*k^2) ≤ ((U x-1)*CFC.sqrt ρ).frobeniusNorm)
    (A : Finset G) (one : 1 ∈ A) (few : (A.card:ℝ) ≤ k)
    (len : A ⊆ V.sets q) (qp : 1 ≤ q) (fit : q^2 ≤ T)
    (comm : ∀ g ∈ V.sets (M^5000000), ∀ h ∈ V.sets (M^5000000), ∀ x ∈ A, ∀ y ∈ A,
      Commute (g*x*g⁻¹) (h*y*h⁻¹)) :
    log (((V.sets 2).image (fun g (a : A) => g⁻¹*(a:G)*g)).card:ℝ) ≤ 10^30*d := by
  obtain ⟨m,r,n,b⟩ := Conj.budget big kb huge room fit
  have joint := Conj.joint V M A (zero_le_one.trans b.mp) comm (n+2) b.outer
  obtain ⟨R,σ,w,u,s,low,unit,diag,cm,ct,cs⟩ := Conj.change_basis st uni _ joint
  have small : (σ.rank:ℝ) ≤ 2*d := (Nat.cast_le.mpr low).trans rank
  obtain ⟨C,_,c,count,eq⟩ := Conj.encode V u s sol big dp size kb dep huge small
    (fun x hx => (cm x).le.trans (move x hx)) (fun x hx => (ct x).le.trans (tv x hx))
    A one few len qp b unit diag
  refine le_trans (Conj.log_factors (V.sets 2) ⟨1,V.one (by norm_num)⟩ c (fun g (a : A) => g⁻¹*(a:G)*g) ?_)
    (count.trans (by linarith only [dp]))
  intro g hg h hh e
  exact Conj.identify V u s big (fun x hx nx => (sep x hx nx).trans (cs x).ge)
    A len qp b w diag hg hh (eq g hg h hh e)

end BabaiDiameter.LogLog.Packing
