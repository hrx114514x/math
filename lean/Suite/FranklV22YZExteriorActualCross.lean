import Suite.FranklV10MaskedCoarsen
import Suite.FranklV10ShiftCrossEntropy
import Suite.FranklV22YZWeightedCross

namespace FranklV22YZExteriorActualCross
open Real Set Finset
open FranklV10Coupling FranklV10MaskedConstants FranklV10MaskedCoarsen
open FranklV10ShiftCrossEntropy
open scoped BigOperators
noncomputable section

variable {Ω C : Type*} [Fintype Ω] [Fintype C] [DecidableEq C]

def mass (p : Ω→ℝ) (obs : Ω→C) (c : C) : ℝ := fiberMass univ p obs c
def bitMass (p : Ω→ℝ) (obs : Ω→C) (bit : Ω→Bool) (c : C) (b : Bool) : ℝ :=
  fiberMass (univ.filter (fun ω=>bit ω=b)) p obs c
def forecast (p : Ω→ℝ) (obs : Ω→C) (bit : Ω→Bool) (c : C) : ℝ :=
  bitMass p obs bit c true / mass p obs c
def bern (z : ℝ) (b : Bool) : ℝ := if b then z else 1-z
def bitKL (u v : ℝ) : ℝ :=
  ∑ b : Bool, bern u b*(log (bern u b)-log (bern v b))

theorem bitMass_total (p : Ω→ℝ) (obs : Ω→C) (bit : Ω→Bool) (c : C) :
    bitMass p obs bit c false+bitMass p obs bit c true=mass p obs c := by
  unfold bitMass mass fiberMass
  simp_rw [sum_filter]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro ω _
  cases bit ω <;> by_cases h : obs ω=c <;> simp [h]

theorem mass_nonneg (p : Ω→ℝ) (obs : Ω→C) (hp : ∀ ω,0≤p ω) (c : C) :
    0≤mass p obs c := sum_nonneg fun ω _=>hp ω

theorem bitMass_nonneg (p : Ω→ℝ) (obs : Ω→C) (bit : Ω→Bool) (hp : ∀ ω,0≤p ω) (c : C) (b : Bool) :
    0≤bitMass p obs bit c b := sum_nonneg fun ω _=>hp ω

theorem mass_times_forecast (p : Ω→ℝ) (obs : Ω→C) (bit : Ω→Bool)
    (hp : ∀ ω,0≤p ω) (c : C) (b : Bool) :
    mass p obs c*bern (forecast p obs bit c) b=bitMass p obs bit c b := by
  have M := mass_nonneg p obs hp c
  have BT := bitMass_total p obs bit c
  by_cases E : mass p obs c=0
  · have Z := bitMass_nonneg p obs bit hp c b
    have Z0 := bitMass_nonneg p obs bit hp c false
    have Z1 := bitMass_nonneg p obs bit hp c true
    cases b <;> rw [E,zero_mul] <;> linarith
  · have U : mass p obs c*forecast p obs bit c=bitMass p obs bit c true := by
      unfold forecast
      field_simp
    cases b
    · simp only [bern,Bool.false_eq_true,if_false,mul_sub,mul_one]
      linarith
    · simpa [bern] using U

theorem forecast_unit (p : Ω→ℝ) (obs : Ω→C) (bit : Ω→Bool)
    (hp : ∀ ω,0≤p ω) (c : C) : forecast p obs bit c∈Icc (0:ℝ) 1 := by
  have M := mass_nonneg p obs hp c
  have BT := bitMass_total p obs bit c
  have N := bitMass_nonneg p obs bit hp c true
  have N' := bitMass_nonneg p obs bit hp c false
  unfold forecast
  rcases eq_or_lt_of_le M with E|E
  · simp [←E]
  · exact ⟨div_nonneg N E.le,(div_le_one E).2 (by linarith)⟩

theorem weighted_bit_regroup (p : Ω→ℝ) (obs : Ω→C) (bit : Ω→Bool)
    (f : C→Bool→ℝ) :
    (∑ ω,p ω*f (obs ω) (bit ω))=∑ c,∑ b,bitMass p obs bit c b*f c b := by
  unfold bitMass fiberMass
  simp_rw [sum_filter,sum_mul,ite_mul,zero_mul]
  let g (ω : Ω) (c : C) (b : Bool) :=
    if bit ω=b then if obs ω=c then p ω*f c b else 0 else 0
  change (∑ ω,p ω*f (obs ω) (bit ω))=∑ c,∑ b,∑ ω,g ω c b
  calc
    _ = ∑ ω,∑ c,∑ b,g ω c b := by
      apply sum_congr rfl
      intro ω _
      dsimp only [g]
      by_cases h : bit ω=true
      · simp [Fintype.sum_bool,h]
      · have H : bit ω=false := Bool.eq_false_of_not_eq_true h
        simp [Fintype.sum_bool,H]
    _ = ∑ c,∑ ω,∑ b,g ω c b := sum_comm
    _ = _ := sum_congr rfl (fun c _=>sum_comm)

theorem actual_bit_cross_identity (p : Ω→ℝ) (obs : Ω→C) (bit : Ω→Bool)
    (hp : ∀ ω,0≤p ω) (q : C→ℝ) :
    (∑ ω,p ω*(-log (bern (q (obs ω)) (bit ω)))) =
      conditionalEntropy univ p bit obs +
      ∑ c,mass p obs c*bitKL (forecast p obs bit c) (q c) := by
  rw [weighted_bit_regroup p obs bit (fun c b=>-log (bern (q c) b)),conditionalEntropy,←sum_add_distrib]
  apply sum_congr rfl
  intro c _
  simp_rw [←mass_times_forecast p obs bit hp c]
  change (∑ b, (mass p obs c*bern (forecast p obs bit c) b)*(-log (bern (q c) b))) =
    mass p obs c*bitEntropy (forecast p obs bit c) +
    mass p obs c*(∑ b,bern (forecast p obs bit c) b*(log (bern (forecast p obs bit c) b)-log (bern (q c) b)))
  simp only [Fintype.sum_bool,bern,if_true,Bool.false_eq_true,if_false,bitEntropy,entropyTerm]
  ring

theorem bitKL_nonneg (u v : ℝ) (U : u∈Icc (0:ℝ) 1) (V : v∈Icc (0:ℝ) 1)
    (S : ∀ b,0<bern u b→0<bern v b) : 0≤bitKL u v := by
  have P : ∀ b : Bool,0≤bern u b := by intro b; cases b <;> simp [bern,U.1,sub_nonneg.mpr U.2]
  have Q : ∀ b : Bool,0≤bern v b := by intro b; cases b <;> simp [bern,V.1,sub_nonneg.mpr V.2]
  have T (x : ℝ) : ∑ b : Bool,bern x b=1 := by simp [Fintype.sum_bool,bern]
  have A := finite_cross_entropy_dominates (univ:Finset Bool) (bern u) (bern v)
    (fun b _=>P b) (fun b _=>Q b) (T u) (T v) (fun b _=>S b)
  unfold bitKL
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  unfold entropyTerm at A
  simp_rw [sum_neg_distrib] at A
  linarith

theorem actual_bit_cross_dominates_conditional (p : Ω→ℝ) (obs : Ω→C) (bit : Ω→Bool)
    (hp : ∀ ω,0≤p ω) (q : C→ℝ)
    (Q : ∀ c,mass p obs c>0→q c∈Icc (0:ℝ) 1)
    (S : ∀ c,mass p obs c>0→∀ b,0<bern (forecast p obs bit c) b→0<bern (q c) b) :
    conditionalEntropy univ p bit obs≤∑ ω,p ω*(-log (bern (q (obs ω)) (bit ω))) := by
  rw [actual_bit_cross_identity p obs bit hp q]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro c _
  rcases eq_or_lt_of_le (mass_nonneg p obs hp c) with h|h
  · simp [←h]
  · exact mul_nonneg h.le (bitKL_nonneg _ _ (forecast_unit p obs bit hp c) (Q c h) (S c h))

end
end FranklV22YZExteriorActualCross
#print axioms FranklV22YZExteriorActualCross.actual_bit_cross_identity
#print axioms FranklV22YZExteriorActualCross.actual_bit_cross_dominates_conditional
