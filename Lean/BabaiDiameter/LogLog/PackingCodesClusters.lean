import BabaiDiameter.LogLog.PackingBlocks
import BabaiDiameter.LogLog.PackingTransport

/-! The same partition and designation work for every pair marginal.
Use the tenth power of the transport horizon for the balance estimate. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Real Finset
open scoped Classical
namespace Codes
variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  {k d B M : ℝ} {V : BallSystem G} {p : Law I} {ρ : I → I → ℝ}
  {R : G → I → I → Prop}

structure Parts (p : Law I) (ρ : I → I → ℝ) (k d M : ℝ) where
  H : Finset I
  label : I → I
  count : ((H.image label).card:ℝ) ≤ 4*d/k^4
  close : ∀ i ∈ H, ∀ j ∈ H, label i = label j → ρ i j ≤ 1/k^30
  D : Finset I
  b : I → I
  rare : p.pr (fun i => i ∉ H ∧ i ∉ D) ≤ 2/k^50
  mass : ∀ j ∈ D.image b, 1/(2*k^50*d) ≤ p.pr (fun i => i ∈ D ∧ b i = j) ∧
    p.pr (fun i => i ∈ D ∧ b i = j) ≤ 8*k^4/d
  small : ∀ i ∈ D, ∀ j ∈ D, b i = b j → ρ i j ≤ 1/k^120
  pair : ∀ (ν : Law (I × I)) (S : I → I → Prop), ν.map Prod.fst = p → ν.map Prod.snd = p →
    (∀ i j a c, S i j → S a c → |ρ i a-ρ j c| ≤ 1/M^1000) →
    ν.pr (fun x => ¬ S x.1 x.2) ≤ 1/M^1000 →
    ∃ (e : Equiv.Perm I) (E : Finset I), (∀ j ∈ D.image b, e j ∈ D.image b) ∧
      Transport.Match p D b M S e E ∧ ν.pr (fun x => x.1 ∈ D ∧ x.2 ∉ D) ≤ 1/M^3

theorem room (big : 10^30 ≤ k) (kb : k^2 ≤ B) (huge : B^10000000 ≤ M) :
    k^1000 ≤ M := by
  have bn : 1 ≤ B := by linarith only [Transport.major big kb]
  calc
    _ = (k^2)^500 := by rw [← pow_mul]
    _ ≤ B^500 := pow_le_pow_left₀ (sq_nonneg k) kb 500
    _ ≤ B^10000000 := pow_le_pow_right₀ bn (by decide)
    _ ≤ _ := huge

set_option maxRecDepth 4096 in
theorem partition (p : Law I) (pp : ∀ i, 0 < p.mass i)
    (ρ : I → I → ℝ) (nn : ∀ i j, 0 ≤ ρ i j) (refl : ∀ i, ρ i i = 0)
    (symm : ∀ i j, ρ i j = ρ j i) (tri : ∀ i j l, ρ i l ≤ ρ i j + ρ j l)
    (diam : ∀ i j, ρ i j ≤ 2) (big : 10^30 ≤ k)
    (size : (Fintype.card I:ℝ) ≤ d) (upper : Real.log d ≤ k^2/10)
    (mb : k^1000 ≤ M) (psd : ∀ c : I → ℝ, 0 ≤ ∑ i, ∑ j, c i*c j*Real.exp (-(ρ i j)^2*k^80)) :
    Nonempty (Parts p ρ k d M) := by
  have mp : 1 ≤ M := (one_le_pow₀ (by linarith only [big] : 1 ≤ k)).trans mb
  obtain ⟨H,label,count,close,low,stable⟩ :=
    balance p pp ρ nn refl symm tri diam big size upper
      (mb.trans (le_self_pow₀ mp (by decide : 10 ≠ 0))) psd
  obtain ⟨D,b,_,rare,mass,small,pair⟩ := light_blocks p ρ nn refl symm tri big size mb H low
  refine ⟨⟨H,label,count,close,D,b,rare,mass,small,?_⟩⟩
  intro ν S a c dist loss
  have eq : (M^10)^100 = M^1000 := (pow_mul M 10 100).symm
  have short := stable ν S a c (by rw [eq]; exact dist) (by rw [eq]; exact loss)
  rw [← pow_mul] at short
  obtain ⟨e,E,perm,keep,act,l⟩ := pair ν S a c dist short
  exact ⟨e,E,perm,⟨keep,act⟩,l⟩

variable (a : Parts p ρ k d M)
include a

omit [Fintype I] in
theorem Parts.project {X : Type} (ν : Law X) (u v : X → I)
    (left : ν.map u = p) (right : ν.map v = p) {S : I → I → Prop}
    (dist : ∀ i j a c, S i j → S a c → |ρ i a-ρ j c| ≤ 1/M^1000)
    (loss : ν.pr (fun z => ¬ S (u z) (v z)) ≤ 1/M^1000) :
    ∃ (e : Equiv.Perm I) (E : Finset I), (∀ j ∈ a.D.image a.b, e j ∈ a.D.image a.b) ∧
      Transport.Match p a.D a.b M S e E ∧
      ν.pr (fun z => u z ∈ a.D ∧ v z ∉ a.D) ≤ 1/M^3 := by
  obtain ⟨e,E,perm,act,l⟩ := a.pair (ν.map fun z => (u z,v z)) S
    (by rw [Law.map_map]; exact left) (by rw [Law.map_map]; exact right)
    dist (by rw [Law.pr_map]; exact loss)
  rw [Law.pr_map] at l
  exact ⟨e,E,perm,act,l⟩

end Codes
end BabaiDiameter.LogLog.Packing
