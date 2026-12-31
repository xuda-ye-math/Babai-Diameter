import BabaiDiameter.LogLog.DepthRootCount

/-! A large subtable either stops at the prescribed derived depth or forces many short roots. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Real Subgroup Vtlean.NonVN

theorem Image.roots {s : Scales} {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {F : Finset G} {k : ℕ} (p : Image s F k) (B : Finset G)
    (sub : B ⊆ F) (incl : diff B ⊆ F) (large : (log s.P)^9 ≤ log (B.card:ℝ))
    {a i r t n m : ℕ} (ap : 1 ≤ a) (it : 3*a+Length.total (10*(1+log s.P)^2) ≤ i)
    (cover : k ≤ a*t) (tp : 1 ≤ t) (fit : 10^5*(i+t) ≤ r)
    (lo : 10^10*(32:ℝ)^(r+i)*log s.P ≤ m) (ms : (m:ℝ) ≤ s.P) (small : (4:ℝ)^(r+i) ≤ s.P)
    (tiny : ∀ c : ℕ, c^8 ≤ 2^r →
      (c:ℝ)*(8*(1+((4^(r+i)+n:ℕ):ℝ))*(log s.P)^11/log (B.card:ℝ)) ≤ 1/20) :
    let L := (1+2*((r+i:ℕ):ℝ)*m)*4^(r+i)
    ∃ E : Finset G, E ⊆ B ∧ E.Nonempty ∧
      (1-3/(log s.P)^9)*log (B.card:ℝ) ≤ log (E.card:ℝ) ∧
      (Layers.term (closure (diff E:Set G)) (r+i+⌈10^7*s.ℓ⌉₊) = ⊥ ∨
        Real.sqrt ((2:ℝ)^r)*n/20 ≤ log ((ball F L).card:ℝ)) := by
  intro L
  obtain ⟨E,eb,en,bound,ext⟩ := extension p.σ p.w p.nn p.mass B (4^(r+i)+n)
    (by linarith only [s.P_large] : 10 ≤ (s.P:ℝ)) p.dim large
  refine ⟨E,eb,en,bound,?_⟩
  have inc := (diff_mono eb).trans incl
  by_cases done : Layers.term (closure (p.σ '' (diff E:Set G))) (r+i) = ⊥
  · exact Or.inl (p.back (diff E:Set G) (Finset.coe_subset.mpr inc) (r+i) small done)
  right
  obtain ⟨g,hg,u,v,init,live⟩ := p.plants E (eb.trans sub) inc lo ms small done
  have lt : 0 < log (s.P:ℝ) := log_pos (by linarith only [s.P_large])
  have bp : 0 < log (B.card:ℝ) := (pow_pos lt 9).trans_le large
  have less : (diff E).image p.σ ⊆ F.image p.σ := Finset.image_subset_image inc
  have inside (w) : g w ∈ closure (↑(F.image p.σ):Set (Equiv.Perm p.I)) :=
    ball_closure (ball_mono_set less (hg w))
  apply p.plant_count E (eb.trans sub) ap it cover tp fit
    (ζ:=8*(1+((4^(r+i)+n:ℕ):ℝ))*(log s.P)^11/log (B.card:ℝ)) (by positivity)
    tiny ext g inside u v init (by positivity) (root_length s.P_large ms small)
  intro x y hx hy
  obtain ⟨ne,h⟩ := live x y hx hy
  exact ⟨ne,ball_mono_set less h⟩

end BabaiDiameter.LogLog.Depth
