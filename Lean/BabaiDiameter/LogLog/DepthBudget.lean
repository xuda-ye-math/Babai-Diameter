import BabaiDiameter.LogLog.DepthBudgetGrowth

/-! Simultaneous parameters for the centralizer test, the Hamming
balls, and the final growth estimate. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Real

theorem budget {s : Scales} (huge : 10^600 ≤ s.q) {k : ℕ} {f β : ℝ}
    (fp : 1 ≤ f) (size : log f ≤ s.W) (mass : f/(2*s.W^5) ≤ β)
    (hi : (k:ℝ) ≤ 10^13*log f) (lo : 10^60*s.ℓ ≤ k) :
    (log s.P)^9 ≤ β ∧ ∃ a i r t n m : ℕ,
      1 ≤ a ∧ 3*a+Length.total (10*(1+log s.P)^2) ≤ i ∧ k ≤ a*t ∧
      1 ≤ t ∧ 10^5*(i+t) ≤ r ∧ 10^10*(32:ℝ)^(r+i)*log s.P ≤ m ∧
      (m:ℝ) ≤ s.P ∧ (4:ℝ)^(r+i) ≤ s.P ∧
      (∀ c : ℕ, c^8 ≤ 2^r →
        (c:ℝ)*(8*(1+((4^(r+i)+n:ℕ):ℝ))*(log s.P)^11/β) ≤ 1/20) ∧
      r+i+⌈10^7*s.ℓ⌉₊ < k ∧
      f*((s.R:ℝ)^1200*((1+2*((r+i:ℕ):ℝ)*m)*4^(r+i)))^(1/s.ℓ) <
        Real.sqrt ((2:ℝ)^r)*n/20 := by
  obtain ⟨a,i,r,ap,it,cover,fit,cut,wide,small⟩ := Budget.lengths hi lo
  have d := Budget.room fp size mass wide small (show i ≤ r by omega)
  obtain ⟨m,ml,mh,mp,logm⟩ := d.tests
  obtain ⟨n,np,logn,records⟩ := d.records
  exact ⟨d.enough,a,i,r,a,n,m,ap,it,cover,ap,fit,ml,mh,d.four,records,cut,
    d.gain huge mp logm np logn⟩

end BabaiDiameter.LogLog.Depth
