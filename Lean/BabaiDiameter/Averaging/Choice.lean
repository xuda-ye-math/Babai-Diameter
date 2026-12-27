import BabaiDiameter.Averaging.Minimax
import BabaiDiameter.Cover.Cap

/-! Choosing one distribution of large caps that works at every allowed shift. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix Real Finset HS Averaging
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {t p η : ℝ}

structure Pack (T : Tests V s R) (μ : Law G) : Prop where
  sub : μ.support ⊆ V.sets (3*T.r)
  atom : Diffuse μ s.atom

theorem Pack.shift {μ : Law G} {k : G} (b : Pack T μ)
    (pp : 0 ≤ p) (fit : 3*T.r+p+1 ≤ R) (hk : k ∈ V.sets p) : Shift T μ k :=
  shift_of_radius (by linarith only [T.r_one]) pp fit b.sub hk

noncomputable def draw (E : Finset G) : Law G :=
  if e : E.Nonempty then unifOn E e else Law.pure 1

theorem pack_of_draw {E : Finset G} (inc : E ⊆ V.sets (3*T.r))
    (large : exp (9*s.h/10) ≤ E.card) : Pack T (draw E) := by
  have ep : 0 < (E.card:ℝ) := (exp_pos _).trans_le large
  have e : E.Nonempty := card_pos.mp (Nat.cast_pos.mp ep)
  rw [draw,dite_eq_left e]
  refine ⟨(support_unifOn E e).subset.trans inc,(Diffuse.unif e).mono ?_⟩
  rw [Scale.atom,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) large

structure Choice (T : Tests V s R) (M : G → Matrix I I ℂ) (γ : Matrix I J ℂ)
    (t p η : ℝ) (ρ : Law (Law G)) : Prop where
  valid : ∀ μ ∈ ρ.support, Pack T μ
  lower : ∀ k ∈ V.sets p,
    (1-3*η)*t ≤ ρ.ex (fun μ => (avg μ M * (M k*γ)).frobeniusNorm^2)

theorem Estimate.choose [Fintype G] (e : Estimate T M γ t)
    (param : Precision s η) (tp : exp (-(2*s.W)) ≤ t)
    (pp : 0 ≤ p) (fit : 3*T.r+p+1 ≤ R)
    (wit : Witness T M γ t p) : ∃ ρ : Law (Law G), Choice T M γ t p η ρ := by
  classical
  let B := (V.sets (3*T.r)).powerset.filter (fun E => exp (9*s.h/10) ≤ E.card)
  let F := fun E k => (avg (draw E) M * (M k*γ)).frobeniusNorm^2
  have response (σ : Law G) (sub : σ.support ⊆ V.sets p) :
      ∃ E ∈ B, (1-3*η)*t ≤ σ.ex (F E) := by
    obtain ⟨E,b,inc,sz,low⟩ := e.large_cap param tp pp fit wit sub
    refine ⟨E,mem_filter.mpr ⟨mem_powerset.mpr inc,sz⟩,?_⟩
    rw [translated_mul] at low
    simpa only [F,draw,dite_eq_left b] using low
  obtain ⟨ν,sub,low⟩ := common ⟨1,V.one pp⟩ F response
  refine ⟨ν.map draw,⟨?_,?_⟩⟩
  · intro μ hμ
    obtain ⟨E,hE,rfl⟩ := Law.mem_support_map.mp hμ
    obtain ⟨inc,sz⟩ := mem_filter.mp (sub hE)
    exact pack_of_draw (mem_powerset.mp inc) sz
  · intro k hk
    rw [Law.ex_map]
    exact low k hk

end BabaiDiameter.Testing
