import BabaiDiameter.LogLog.ScreenDevice

/-! Logarithmic centralizer sizes in balls. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Screen
open Real Matrix HS Moments
open scoped ComplexOrder MatrixOrder

open BabaiDiameter.Testing (Scale)
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R b α t : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {v y : Matrix I I ℂ} {u : Settings α} {μ ν : Law G}

open Conjugacy
open scoped Classical
variable {w H r a l : ℝ} {x : G}

def center (V : BallSystem G) (r : ℝ) (x : G) :=
  log (((V.sets r).filter (fun g => Commute g x)).card:ℝ)

def Thin (V : BallSystem G) (R L : ℝ) : Prop :=
  ∀ x ∈ V.sets R, x ≠ 1 → center V R x ≤ L

theorem central (V : BallSystem G) (x : G) (rp : 0 ≤ r) (le : 2*r ≤ l) :
    Central (V.sets r) x (exp (center V l x)) := by
  let S := (V.sets l).filter (fun g => Commute g x)
  have ne : S.Nonempty := ⟨1,Finset.mem_filter.mpr
    ⟨V.one (by linarith only [rp,le]),Commute.one_left _⟩⟩
  refine ⟨S,(exp_log (Nat.cast_pos.mpr (Finset.card_pos.mpr ne))).symm.le,?_⟩
  intro u hu v hv c
  exact Finset.mem_filter.mpr
    ⟨V.mono (by linarith only [le]) (V.mul rp rp hu (V.inv hv)),c⟩

theorem thin_exposure (vol : Volume V s R) (outer : 100 ≤ R)
    (thin : Thin V R (s.h/10)) : Exposure V s 1 2 := by
  intro x hx ne
  refine ⟨_,central V x zero_le_one (by linarith only [outer] : 2*1 ≤ R),?_⟩
  have h := thin x (V.mono (by linarith only [outer]) hx) ne
  apply le_trans (mul_le_mul_of_nonneg_right
    (vol.card (by linarith only [outer])) (exp_pos _).le)
  rw [vol.base,Scale.size,← exp_add,← exp_add,exp_le_exp]
  linarith only [s.hpos,h]

theorem Radii.regular (T : Radii V s R) (thin : Thin V R (s.ζ*s.n/100)) :
    T.Regular := by
  intro x hx
  obtain ⟨S,bd,act⟩ := central V x T.bp
    (by linarith only [T.room,T.order,T.r_one] : 2*T.b ≤ R)
  exact ⟨S,bd.trans (exp_le_exp.mpr
    (thin x (T.diff_dom (T.subset hx)) (T.mem.mp hx).2.1)),act⟩

variable (u : Device α)

structure Choice (u : Device α) (V : BallSystem G) (w H R : ℝ) where
  s : Scale
  setup : Setup u.toSettings s
  eq : s.h = H
  height : s.W = w
  err : s.ε = exp (-(50*w))
  lo : H/(u.K*w) ≤ s.ζ*s.n/100
  hi : s.ζ*s.n ≤ H/w
  T : Radii V s R
  bl : T.b ≤ w^3

theorem Device.choose (kw : u.K ≤ w) (kh : u.K*w^2 ≤ H)
    (eq : log ((V.sets 1).card:ℝ) = H) (le : w^6 ≤ R)
    (top : log ((V.sets R).card:ℝ) ≤ H+H/1000) :
    Nonempty (Choice u V w H R) := by
  obtain ⟨s,hs,we,err,⟨a⟩,hi,lo,n,np,fit,bl,room⟩ := u.setup kw kh
  have vol : Volume V s R := by
    constructor
    · rw [hs,← eq,exp_log (Nat.cast_pos.mpr (V.positive zero_le_one))]
    · rw [Scale.size,hs,← log_le_iff_le_exp
        (Nat.cast_pos.mpr (V.positive ((by positivity : 0 ≤ w^6).trans le)))]
      exact top
  obtain ⟨T,_,upper⟩ := vol.select np fit le_rfl (room.trans le)
  exact ⟨s,a,hs,we,err,lo,hi,T,upper.trans bl⟩

end BabaiDiameter.LogLog.Screen
