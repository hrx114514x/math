import Suite.FKSSamplingCompressionRootsGrid
import Suite.FKSSamplingCompressionArithmeticWidth
import Suite.FKSSamplingNestedDecompositionWidth
import Suite.FKSSamplingPlaneRestoreWidth
import Suite.FKSSamplingExecutableCompressedFairBudget
import Suite.FKSSamplingCapacityCompressBits

namespace FKS
open LeanSuite.SamplingThinning
variable {E : Type} [LinearOrder E] [Fintype E]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000

theorem cap_sampling_exec_compression_roots_grid (cols : List E) (hCols : ∀ e,e∈cols)
    (ok : Finset E→Prop) (n : ℕ) (L : List (SamplingAtom E)) (D : ℕ)
    (hL : CapSamplingListProbability ok L) (hD : 0<D) (hn : L.length<n)
    (hGrid : ∀ a∈L,denominatorGrid D a.1) :
    ∀ R∈samplingExecCompressionRoots cols n L,
      CapSamplingListProbability ok R ∧
        ∃ C : ℕ, 0<C ∧ C≤samplingCircuitPivotBound (Fintype.card E)^L.length ∧
          ∀ a∈R,denominatorGrid (D*C) a.1 := by
  let B := samplingCircuitPivotBound (Fintype.card E)
  have hB : 1≤B := sampling_circuit_pivot_bound_pos _
  induction n generalizing L D with
  | zero => omega
  | succ n ih =>
    have hCur : ∀ a∈L,denominatorGrid (D*1) a.1 := by simpa only [mul_one] using hGrid
    intro R hR
    by_cases H : L.length≤Fintype.card E+1
    · have hRL : R=L := by simpa [samplingExecCompressionRoots,H] using hR
      subst R
      exact ⟨hL,1,by decide,one_le_pow₀ hB,hCur⟩
    obtain ⟨P,p,hP,hp,hLen,hLaw,_,hPG⟩ :=
      cap_sampling_exec_compress_prefix_correct cols hCols ok L hL (by omega)
    have hpB := sampling_exec_compress_prefix_pivot_bound cols hCols L P p (by omega) hP
    have hPC : samplingExecCompressPrefixCached cols L=some (P,p) :=
      (sampling_exec_compress_prefix_cached_eq _ _).trans hP
    have HR : R=L ∨ R∈samplingExecCompressionRoots cols n P := by
      simpa only [samplingExecCompressionRoots,H,if_false,hPC,List.mem_cons] using hR
    rcases HR with rfl|HR
    · exact ⟨hL,1,by decide,one_le_pow₀ hB,hCur⟩
    obtain ⟨hLawR,c,hc,hcB,hRG⟩ :=
      ih P (D*p) hLaw (Nat.mul_pos hD hp) (by omega) (hPG D hGrid) R HR
    refine ⟨hLawR,p*c,Nat.mul_pos hp hc,?_,?_⟩
    · calc
        _ ≤ B*B^P.length := Nat.mul_le_mul hpB hcB
        _ = B^(P.length+1) := by rw [pow_succ,mul_comm]
        _ ≤ _ := Nat.pow_le_pow_right hB (by omega)
    · simpa only [Nat.mul_assoc] using hRG

theorem cap_sampling_cached_compression_prefix_numeric_width (ok : Finset E→Prop) (cols : List E)
    (hCols : ∀ e,e∈cols) (L : List (SamplingAtom E)) (D d : ℕ) (hD : 0<D) (hBit : D≤2^d)
    (hL : CapSamplingListProbability ok L) (hGrid : ∀ p∈L,denominatorGrid D p.1)
    (hLen : Fintype.card E+1<L.length) :
    let m := Fintype.card E
    let A := L.take (m+2)
    let W := (2:ℤ)^(1+2*(d+samplingCompressionPivotBits m))
    ∀ z : Fin A.length→ℚ,
      samplingExecCircuitCached cols (fun j=>(A.get j).2)=some z →
      let w (j : Fin A.length) := (A.get j).1
      let u := samplingIntegralCircuit z
      let C := samplingCircuitCandidates w u
      (∀ a∈C,samplingRationalBitsBox W a.2) ∧
      ∀ p,samplingOrderedMin C=some p → ∀ j,
        samplingRationalBitsBox W (p.2*(u j:ℚ)) ∧
        samplingRationalBitsBox W (w j-p.2*(u j:ℚ)) := by
  intro m A W z hz w u C
  have hAL : A.length=m+2 := by
    unfold A
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have hAM : ∀ a∈A,a∈L := fun a ha=>List.mem_of_mem_take ha
  have hW : ∀ a∈A,samplingRationalBitsBox ((2:ℤ)^d) a.1 := by
    intro a ha
    have h := hAM a ha
    obtain ⟨w',hw⟩ := hGrid a h
    have hDq : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
    exact sampling_box_of_unit_grid (D:ℤ) w' _ a.1 (by exact_mod_cast hD) (by exact_mod_cast hBit)
      (by
        rw [Int.cast_natCast]
        exact (eq_div_iff hDq).mpr hw)
      (hL.1 a h).1
      ((sampling_one_weight_le_total (fun b hb=>(hL.1 b hb).1) a h).trans hL.2.le)
  rw [sampling_exec_circuit_cached_eq] at hz
  have H := sampling_exec_compression_extra_arithmetic_width cols hCols A (by omega) _ hW z hz
  let K := samplingCompressionPivotBits m
  let U : ℤ := ((samplingCircuitCoeffBound m A.length)^(A.length+1):ℕ)
  have hUK : U≤(2:ℤ)^K := by
    unfold U K
    rw [hAL]
    exact_mod_cast sampling_circuit_pivot_power_two m
  have hU0 : 0≤U := by unfold U; positivity
  have hWU : (2:ℤ)^d*U≤(2:ℤ)^(d+K) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hUK (by positivity)
  have hWU2 : (2:ℤ)^d*U*U≤(2:ℤ)^(d+K+K) := by
    rw [pow_add]
    exact mul_le_mul hWU hUK hU0 (by positivity)
  have hWU3 : 2*((2:ℤ)^d*((2:ℤ)^d*U*U))≤W := by
    calc
      _ ≤ 2*((2:ℤ)^d*(2:ℤ)^(d+K+K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWU2 (by positivity)) (by norm_num)
      _ = W := by
        change 2*((2:ℤ)^d*(2:ℤ)^(d+K+K))=(2:ℤ)^(1+2*(d+K))
        calc
          _ = (2:ℤ)^1*((2:ℤ)^d*(2:ℤ)^(d+K+K)) := by rw [pow_one]
          _ = _ := by rw [← pow_add,← pow_add]; congr 1; omega
  have hMono1 : (2:ℤ)^(d+K)≤W := pow_le_pow_right₀ (by norm_num) (by change _≤1+2*(d+K); omega)
  have hMono2 : (2:ℤ)^(d+K+K)≤W := pow_le_pow_right₀ (by norm_num) (by change _≤1+2*(d+K); omega)
  exact ⟨fun a ha=>sampling_rat_box_mono _ (H.1 a ha) (hWU.trans hMono1),
    fun p hp j=>⟨sampling_rat_box_mono _ (H.2 p hp j).1 (hWU2.trans hMono2),
      sampling_rat_box_mono _ (H.2 p hp j).2 hWU3⟩⟩

#print axioms cap_sampling_exec_compression_roots_grid
#print axioms cap_sampling_cached_compression_prefix_numeric_width
end FKS
