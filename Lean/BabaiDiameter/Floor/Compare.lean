import BabaiDiameter.Floor.Dominate
import BabaiDiameter.Orbit.Shift

/-! Compare the two draws obtained from conjugacy to independent uniform samples. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Tests
open Matrix Real Finset
variable {G : Type*} [Group G] {V : BallSystem G} {s : Scale} {R : ℝ}
  (T : Tests V s R) {x u g : G}

theorem conj_mem (hx : x ∈ V.sets 2) (hg : g ∈ V.sets 1) :
    g⁻¹*x*g ∈ V.sets 4 := by
  simpa using V.mono (by norm_num : (2:ℝ)*1+2 ≤ 4)
    (V.conjugate zero_le_one (by norm_num : (0:ℝ) ≤ 2) (V.inv hg) hx)

theorem five_mem (hx : x ∈ V.sets 2) (hg : g ∈ V.sets 1) (hu : u ∈ V.sets 1) :
    u*(g⁻¹*x*g) ∈ V.sets 5 :=
  V.mono (by norm_num : (1:ℝ)+4 ≤ 5)
    (V.mul zero_le_one (by norm_num : (0:ℝ) ≤ 4) hu (conj_mem hx hg))

theorem five_dom (T : Tests V s R) : V.sets 5 ⊆ V.sets R :=
  V.mono (by linarith only [T.outer])

theorem five (V : BallSystem G) : (V.sets 5).Nonempty := ⟨1,V.one (by norm_num)⟩

variable [Fintype G]

theorem compare (hx : x ∈ V.sets 2) (ne : x ≠ 1)
    (tight : ((V.sets 5).card:ℝ) ≤ exp (s.h+s.W*s.n))
    (f : G × G → ℝ) (nn : ∀ p, 0 ≤ f p) :
    T.data.ν.ex (fun u => T.data.ν.ex (fun g => f (u,u*(g⁻¹*x*g)))) ≤
      s.τ * exp (s.W*s.n) ^ 2 *
        ((unifOn (V.sets 5) (five V)).prod (unifOn (V.sets 5) (five V))).ex f := by
  let μ := unifOn (V.sets 5) (five V)
  let B := exp (s.W*s.n)
  have cost : exp (-s.h)*(V.sets 5).card ≤ B :=
    (mul_le_mul_of_nonneg_left tight (exp_pos _).le).trans_eq
      (by rw [← exp_add,neg_add_cancel_left])
  have dom : Dominated T.data.ν μ B :=
    (T.ν_mass.dominated (five V) (T.ν_support.subset.trans
      (V.mono (by norm_num)))).mono cost
  have fib := T.toVolume.fiber zero_le_one (by linarith only [T.outer] : 2*1 ≤ R)
    (T.diff_dom hx) ne
  have point (u : G) (hu : u ∈ T.data.ν.support) :
      T.data.ν.ex (fun g => f (u,u*(g⁻¹*x*g))) ≤ s.τ*B*μ.ex (fun y => f (u,y)) := by
    have sub : (T.data.ν.map fun g => u*(g⁻¹*x*g)).support ⊆ V.sets 5 := by
      intro y hy
      obtain ⟨g,hg,rfl⟩ := Law.mem_support_map.mp hy
      exact five_mem hx (T.ν_support.subset hg) (T.ν_support.subset hu)
    have cmp := ((fib.translated T.ν_support.subset T.ν_mass u).dominated (five V) sub)
    rw [mul_assoc] at cmp
    exact (cmp.mono (mul_le_mul_of_nonneg_left cost s.τ_pos.le)).ex
      (f := fun y => f (u,y)) fun y => nn _
  apply (T.data.ν.ex_mono_support point).trans
  rw [Law.ex_const_mul,Law.ex_prod]
  have b := dom.ex (f := fun u => μ.ex (fun y => f (u,y))) fun _ => Law.ex_nonneg _ _ fun _ => nn _
  apply le_trans (mul_le_mul_of_nonneg_left b (mul_nonneg s.τ_pos.le (exp_pos _).le))
  change s.τ * B * (B * μ.ex _) ≤ s.τ*B^2*μ.ex _
  exact le_of_eq (by ring)

end BabaiDiameter.Testing.Tests
