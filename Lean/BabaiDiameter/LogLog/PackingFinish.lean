import BabaiDiameter.LogLog.PackingFinishSteps

/-! The four record costs and the final commuting table. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Finish
open scoped Classical commutatorElement

theorem finish {G : Type} [Group G] [Fintype G] (V : BallSystem G) {t m : ℕ}
    (sol : Layers.term (⊤ : Subgroup G) t = ⊥) {v s r L : ℝ} (lo : 10 ≤ v)
    (room : ((t:ℝ)+1)*(m+1)*10000*v ≤ s) (len : (4:ℝ)^t*s ≤ r)
    (short : ShortChains (V.sets (10*r):Set G) m)
    (conj : ∀ A : Finset G, 1 ∈ A → A.card ≤ m+1 → A ⊆ V.sets (4*r) →
      (∀ g ∈ V.sets (v/2), ∀ h ∈ V.sets (v/2), ∀ x ∈ A, ∀ y ∈ A,
        Commute (g*x*g⁻¹) (h*y*h⁻¹)) →
      Real.log (((V.sets 2).image (fun g (a : A) => g⁻¹*(a:G)*g)).card:ℝ) ≤ L)
    (arrays : ∀ {A B : Type} [Fintype A] [Fintype B], Fintype.card A ≤ m+1 →
      Fintype.card B ≤ m+1 → ∀ Y : Finset G, Y.Nonempty → Y ⊆ V.sets 2 →
      ∀ (x : A → G) (z : B → G) (f : G → A → B → G),
        (∀ i, x i ∈ V.sets r) → (∀ j, z j ∈ V.sets r) →
        ((∀ y i j, f y i j = ⁅y,z j⁆) ∨ (∀ y i j, f y i j = ⁅y*x i*y⁻¹,z j⁆)) →
        (∀ y ∈ Y, ∀ i j, (∀ a, Commute (f y i j) (x a)) ∧
          (∀ b, Commute (f y i j) (z b)) ∧ ∀ g ∈ Y, Commute (f y i j) g) →
        Real.log ((Y.image f).card:ℝ) ≤ L)
    (single : ∀ Y : Finset G, Y.Nonempty → Y ⊆ V.sets 2 →
      (∀ a ∈ Y, ∀ b ∈ Y, Commute a b) → Real.log (Y.card:ℝ) ≤ L)
    (E : Finset G) (ne : E.Nonempty) (sub : E ⊆ V.sets 2)
    (pair : ∀ x ∈ E, ∀ y ∈ E, x⁻¹*y ∈ V.sets 2) :
    Real.log (E.card:ℝ) ≤ 5*L := by
  have sp : 2 ≤ s := (Ladder.enough (t:=t) (m:=m) lo).trans room
  have lower : 2 ≤ r := sp.trans ((le_mul_of_one_le_left
    (by linarith only [sp] : 0 ≤ s) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))).trans len)
  have chain : ShortChains (V.sets r:Set G) m := by
    rintro ⟨a,b,mem,neg,comm⟩
    have le := V.mono (by linarith only [lower] : r ≤ 10*r)
    exact short ⟨a,b,fun i => ⟨le (mem i).1,le (mem i).2⟩,neg,comm⟩
  obtain ⟨B,basic,shift,central,pairs⟩ := layers V sol lo room len chain
  let d : Stack V v r m L := ⟨lo,lower,short,conj,arrays,B,basic,shift,central,pairs⟩
  obtain ⟨X,xs,xc,test⟩ := d.sample 0 (by decide)
  obtain ⟨Y₁,p₁,h₁,c₁⟩ := d.first (E:=E) ⟨ne,sub,pair⟩
  obtain ⟨Y₂,p₂,h₂,c₂⟩ := d.second p₁ c₁ xs xc
  obtain ⟨Y₃,p₃,h₃,c₃⟩ := d.third p₂ c₂ xs
  obtain ⟨Y₄,p₄,h₄,c₄⟩ := d.fourth p₃ c₃ xs xc test
  linarith only [h₁,h₂,h₃,h₄,single Y₄ p₄.ne p₄.sub c₄]

end BabaiDiameter.LogLog.Packing
