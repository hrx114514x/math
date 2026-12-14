import Suite.FKSSamplingExecutableFairHandoff
import Mathlib.Data.Nat.Factorial.Basic

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
noncomputable section

theorem sampling_integer_le_pow_two (k : ℕ) : k+1≤2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

def samplingBasicDetBits (V E : Type) [Fintype V] [Fintype E] : ℕ :=
  Fintype.card E*(Fintype.card E+max 1 (Fintype.card V))

theorem samplingBasicDenominatorBound_pow_two (V E : Type) [Fintype V] [Fintype E] :
    (samplingBasicDenominatorBound V E).toNat≤2^(samplingBasicDetBits V E) := by
  let m := Fintype.card E
  let v := max 1 (Fintype.card V)
  have H : samplingBasicDenominatorBound V E=((m.factorial*v^m:ℕ):ℤ) := by
    unfold samplingBasicDenominatorBound m v
    push_cast
    rfl
  have hM : m≤2^m := (Nat.le_succ _).trans (sampling_integer_le_pow_two m)
  have hV : v≤2^v := (Nat.le_succ _).trans (sampling_integer_le_pow_two v)
  rw [H,Int.toNat_ofNat]
  calc
    _ ≤ m^m*v^m := Nat.mul_le_mul_right _ (Nat.factorial_le_pow m)
    _ ≤ (2^m)^m*(2^v)^m := Nat.mul_le_mul (Nat.pow_le_pow_left hM _) (Nat.pow_le_pow_left hV _)
    _ = _ := by
      change _=(2:ℕ)^(m*(m+v))
      rw [← pow_mul,← pow_mul,← pow_add]
      congr 1
      ring

theorem sampling_all_rank_den_pow_two (n : ℕ) :
    samplingAllRankDen n≤2^(2*(n+1)*(n+1)) := by
  apply (sampling_all_rank_den_bound n).2.trans
  have H : n+1≤2^(n+1) := (Nat.le_succ _).trans (sampling_integer_le_pow_two (n+1))
  calc
    _ = (n+1)^(2*(n+1)) := by rw [pow_mul]
    _ ≤ (2^(n+1))^(2*(n+1)) := Nat.pow_le_pow_left H _
    _ = _ := by rw [← pow_mul]; congr 1; ring

section
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingOrdinaryGridBits (ed : E→Finset V) (q : E→ℚ) (n : ℕ) : ℕ :=
  let X := {e : E // 2≤(ed e).card}
  let q' (e : X) := q e.val
  let m := Fintype.card X
  samplingInputDenBits q+samplingInputDenBits q'+samplingBasicDetBits V X*(2*m+1)+
    samplingExplicitBitCap n*samplingExplicitFuel n+2*(n+1)*(n+1)

theorem ordinary_grid_numeric_bits (ed : E→Finset V) (q : E→ℚ) (n : ℕ) :
    let X := {e : E // 2≤(ed e).card}
    let q' (e : X) := q e.val
    let m := Fintype.card X
    let G := 2^(samplingExplicitBitCap n*samplingExplicitFuel n)*samplingAllRankDen n
    let M := (samplingBasicDenominatorBound V X).toNat
    samplingInputDen q*(samplingInputDen q'*M^m*(G*M^(m+1)))≤2^samplingOrdinaryGridBits ed q n := by
  intro X q' m G M
  let b := samplingBasicDetBits V X
  let k := samplingExplicitBitCap n*samplingExplicitFuel n
  let u := 2*(n+1)*(n+1)
  have hB : M≤2^b := samplingBasicDenominatorBound_pow_two V X
  have hR : G≤2^(k+u) := by
    unfold G
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (sampling_all_rank_den_pow_two n)
  calc
    _ ≤ 2^samplingInputDenBits q*(2^samplingInputDenBits q'*(2^b)^m*(2^(k+u)*(2^b)^(m+1))) :=
      Nat.mul_le_mul (sampling_input_den_bit_bound q).2
        (Nat.mul_le_mul
          (Nat.mul_le_mul (sampling_input_den_bit_bound q').2 (Nat.pow_le_pow_left hB _))
          (Nat.mul_le_mul hR (Nat.pow_le_pow_left hB _)))
    _ = _ := by
      change _=(2:ℕ)^(samplingInputDenBits q+samplingInputDenBits q'+b*(2*m+1)+k+u)
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
      congr 1
      ring

/-- Any actual ordinary sampler output has a common denominator with
these explicit bit bounds, plus exact finite-ticket sampling. -/
theorem ordinary_exec_common_bit_width (ed : E→Finset V) (q : E→ℚ) (n : ℕ)
    (hn : 2≤n) (Vlist : List V) (hV : ∀ v,v∈Vlist) (hE : Fintype.card E≤n)
    (hr : ∀ e,1≤(ed e).card ∧ (ed e).card≤n) (hq : Feasible ed (fun e=>(q e:ℝ))) :
    ∃ (L : List (SamplingAtom E)) (D : ℕ),
      samplingExecOrdinary ed q n Vlist=some L ∧
      SamplingListProbability ed L ∧
      (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
      0<D ∧ Nat.clog 2 D≤samplingOrdinaryGridBits ed q n ∧
      ∀ a∈L,denominatorGrid D a.1 := by
  obtain ⟨L,D,hRun,hLaw,_,hExact,hD,hB,hGrid⟩ :=
    sampling_exec_ordinary_correct ed q n hn Vlist hV hE hr hq
  have h := hB.trans (ordinary_grid_numeric_bits ed q n)
  exact ⟨L,D,hRun,hLaw,hExact,hD,(Nat.le_pow_iff_clog_le (by decide : 1<(2:ℕ))).mp h,hGrid⟩
end

#print axioms ordinary_exec_common_bit_width
end
end FKS
