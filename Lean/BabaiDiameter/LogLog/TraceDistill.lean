import BabaiDiameter.LogLog.TraceDrop
import BabaiDiameter.LogLog.TraceBoundary

/-! On the chosen short ball, either a spectral projection has the
required trace deficit or a nonidentity move can be halved. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Trace
open Matrix Real Finset Balance Motion
open scoped ComplexOrder
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]

variable {X : ℕ} {Ω : Finset G} {V : BallSystem G} {s t v ε : ℝ}
  {M : G → Matrix I I ℂ}

def Success (S : Finset G) (M : G → Matrix I I ℂ) (X : ℕ) : Prop :=
  ∃ P : Matrix I I ℂ, IsStarProjection P ∧
    (∀ x ∈ S, (P*M x - M x*P).frobeniusNorm ≤ 1/(X:ℝ)^980) ∧
    ∀ x ∈ S, x ≠ 1 → ‖(P*M x).trace‖ < (1-gain)*P.rank

omit [DecidableEq I] in
theorem gram_op (L : Fin tests → Matrix I I ℂ) (op : ∀ i, (L i).opNorm ≤ 2) :
    (gram L).opNorm ≤ 4*tests := by
  apply (opNorm_sum_le _ _).trans
  have b (i : Fin tests) : (L i * (L i)ᴴ).opNorm ≤ 4 := by
    apply (opNorm_mul_le _ _).trans
    rw [opNorm_conjTranspose]
    exact (mul_le_mul (op i) (op i) (opNorm_nonneg _) (by norm_num)).trans (by norm_num)
  simpa [nsmul_eq_mul,mul_comm] using sum_le_sum (s:=univ) fun i _ => b i

theorem floor_root (large : (10:ℝ)^40 ≤ X) {d : ℕ} (dim : (d:ℝ) ≤ (X:ℝ)^3) :
    √(d:ℝ) ≤ (X:ℝ)^2 := by
  rw [sqrt_le_iff]
  refine ⟨sq_nonneg _,dim.trans ?_⟩
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith only [large]) (by decide)

omit [DecidableEq I] in
theorem bound_B {B : Matrix I I ℂ} (large : (10:ℝ)^40 ≤ X)
    (dim : (Fintype.card I:ℝ) ≤ (X:ℝ)^3) (op : B.opNorm ≤ 4*tests) :
    B.frobeniusNorm ≤ (X:ℝ)^5 := by
  apply (frobeniusNorm_le_opNorm_mul_sqrt_card _).trans
  apply (mul_le_mul op (floor_root large dim) (sqrt_nonneg _) (by positivity)).trans
  rw [count,show 5 = 3+2 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_right
    (le_trans (by norm_num : 4*(10:ℝ)^104 ≤ (10^40)^3)
      (pow_le_pow_left₀ (by positivity) large _)) (by positivity)

theorem fit_cut (large : (10:ℝ)^40 ≤ X) {d : ℕ} (dim : (d:ℝ) ≤ (X:ℝ)^3) :
    3*(1/(X:ℝ)^5)*d ≤ 1 := by
  have xp : 0 < (X:ℝ) := by linarith
  have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^40) large 2
  field_simp
  rw [show 5 = 2+3 from rfl,pow_add]
  nlinarith only [mul_le_mul_of_nonneg_right (show 3 ≤ (X:ℝ)^2 by linarith)
    (show 0 ≤ (X:ℝ)^3 by positivity),dim]

theorem scale_cut (large : (10:ℝ)^40 ≤ X) :
    4*(1/(X:ℝ)^1000)*(X:ℝ)^5 ≤ 1/(X:ℝ)^5 * (1/(X:ℝ)^980) := by
  have xp : 0 < (X:ℝ) := by linarith
  have a : 4 ≤ (X:ℝ)^10 := (show 4 ≤ (X:ℝ) by linarith).trans
    (le_self_pow₀ (by linarith) (by decide))
  rw [show 1000 = 10+(5+(5+980)) from rfl,pow_add,pow_add,pow_add]
  field_simp
  exact a

set_option maxRecDepth 15000 in
theorem distill (b : Budget V tests t Ω ε M)
    (large : (10:ℝ)^40 ≤ X) (dim : (Fintype.card I:ℝ) ≤ (X:ℝ)^3)
    (prec : ε ≤ 1/(X:ℝ)^1000)
    (sp : 0 ≤ s) (vp : 0 ≤ v) (le : s+v ≤ t)
    (small : ((V.sets (s+v)).card:ℝ) ≤ (1+1/(X:ℝ)^1000)*(V.sets v).card)
    (miss : ¬ Success (V.sets s) M X) {w : G} (hw : w ∈ V.sets t) (nw : w ≠ 1) :
    ∃ z ∈ V.sets (100*tests^2*t), z ≠ 1 ∧
      (M z-1).frobeniusNorm ≤ (M w-1).frobeniusNorm/2 := by
  have pos : 0 < (M w-1).frobeniusNorm := lt_of_lt_of_le (by norm_num) (b.floor hw nw)
  obtain ⟨g,U,L,a⟩ := sample V b.model b.large (b.sub hw) pos b.pos b.room
  let B := gram L
  let H := mean (V.sets v) M B
  have hp : H.PosSemidef := mean_pos _ _ (gram_pos L)
  have xp : 0 < (X:ℝ) := by linarith only [large]
  obtain ⟨u,lo,hi,gap⟩ := interval hp.isHermitian.eigenvalues (by positivity)
    (fit_cut large dim)
  have sub := V.mono ((le_add_of_nonneg_right vp).trans le)
  have op := gram_op L a.op
  have acc (x) (hx : x ∈ V.sets s) :
      (spectralCut H u*M x - M x*spectralCut H u).frobeniusNorm ≤ 1/(X:ℝ)^980 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1/(X:ℝ)^5 by positivity)
    apply (cut_intertwiner hp.isHermitian hp.isHermitian (by positivity) gap (M x)).trans
    rw [frobeniusNorm_sub_comm]
    have c := mean_comm b.model (V.positive vp) (V.mono (le_add_of_nonneg_left sp))
      ((V.mono le).trans b.sub) small prec (b.sub (sub hx))
      (fun _ hg => V.mul sp vp hx hg) B
    exact c.trans ((mul_le_mul_of_nonneg_left (bound_B large dim op)
      (by positivity)).trans (scale_cut large))
  have bad : ¬ ∀ x ∈ V.sets s, x ≠ 1 → ‖(spectralCut H u*M x).trace‖ <
      (1-gain)*(spectralCut H u).rank := fun h => miss ⟨spectralCut H u,cut_projection hp.isHermitian _,acc,h⟩
  push Not at bad

  obtain ⟨y,hy,ny,fail⟩ := bad
  have mid := V.mono ((le_add_of_nonneg_left sp).trans le)
  obtain ⟨tr,oph,near⟩ := mean_properties (V.positive vp)
    (fun _ h => b.model.unitary _ (b.sub (mid h)))
    (fun i h => a.invariant _ ⟨i,mid h,rfl⟩)
  have eq : H.trace.re = tests*(M w-1).frobeniusNorm^2 := by
    rw [show H.trace = _ from tr,gram_trace]
    simp only [a.norm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  obtain ⟨c,hc,size⟩ := slow B hp pos.le eq (oph.trans op) near lo hi
    (b.model.unitary _ (b.sub (sub hy))) fail
  exact contraction b a hw nw (sub hy) ny hc size

end BabaiDiameter.LogLog.Trace
