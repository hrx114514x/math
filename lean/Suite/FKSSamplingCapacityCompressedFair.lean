import Suite.FKSSamplingCapacityCompressRun
import Suite.FKSSamplingCapacityCompressReader
import Suite.FKSSamplingCapacityRationalGrid
import Suite.FKSSamplingExecutableCompressedFairBudget

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingRejection LeanSuite.SamplingThinning
set_option maxHeartbeats 6200000
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

theorem cap_grid_run_rational_compressed_exact_fair
    (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ) (hq : ∀ e,0≤q e ∧ q e≤1)
    (hrank : ∀ e,(ed e).Nonempty)
    (hcap : ∀ v,(∑ e∈incidentEdges ed v,q e)≤(cap v:ℚ)) :
    let n := capGridSize V (capGridBigLabels ed (capGridInputMass q)).length
    let U := (n+1)*(1+samplingExplicitFuel n+n+n^2)+n+Fintype.card V*Fintype.card E
    let bits := capGridRationalDrawBudget n (samplingInputDenBits q)+
      samplingCompressionPivotBits (Fintype.card E)*U
    ∃ L G,
      capGridRunRationalCapacityCompressed ed cap q hq=some (L,G) ∧
      L.length≤Fintype.card E+1 ∧
      CapSamplingListProbability (CapacityMatching ed cap) L ∧
      (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
      let A := samplingTicketSize L
      let C := samplingTicketCounts L
      0<A ∧ C.sum=A ∧
      (∀ r<A,∃ M,samplingReadTicket L r=some M ∧ CapacityMatching ed cap M) ∧
      (∀ e,(∑' k : ℕ, (((roundSize A-A:ℕ):ℝ)^k *
        (samplingEdgeTicketCount L C e:ℝ) / (roundSize A:ℝ)^(k+1)))=
          (rationalDiscount (ed e).card*q e:ℚ)) ∧
      ((Nat.clog 2 A:ℕ):ℝ)*(∑' k : ℕ, (1-(A:ℝ)/(roundSize A:ℝ))^k)
        ≤2*(bits:ℝ)*(Fintype.card E+1:ℕ) := by
  intro n U bits
  let D := capGridInputDen q
  let x := capGridInputMass q
  let hx := fun e=>cap_grid_input_mass_le q e (hq e).1 (hq e).2
  let b := capGridCapacityClip ed cap
  have hD := cap_grid_input_den_pos q
  have hCap := cap_grid_input_mass_feasible ed cap q (fun e=>(hq e).1) hcap
  obtain ⟨P,hRun,hP,hFeas,hLen,hMass⟩ := cap_grid_run_integer_tickets_correct ed b D hD x hx hrank
    (cap_grid_capacity_clip_feasible ed cap D x hx hCap)
  change capGridRunRationalCapacity ed cap q hq=some P at hRun
  obtain ⟨P',hR',_,_,hBW,_⟩ :=
    cap_grid_run_rational_capacity_draw_budget ed cap q hq hrank hcap
  have hEq : P'=P := Option.some.inj (hR'.symm.trans hRun)
  subst P'
  have hUse (a : ℕ×Finset E) (ha : a∈P) : CapacityMatching ed cap a.2 :=
    fun v=>(hFeas a ha v).trans (min_le_left _ _)
  obtain ⟨L,G,hComp,hLaw,hSize,hG,hGB,hGrid,hM⟩ :=
    cap_grid_compress_tickets_correct P (CapacityMatching ed cap) hP hUse
  have hMarg (e : E) : listSampleMarginal e L=rationalDiscount (ed e).card*q e := by
    rw [hM,hMass,show (x e:ℚ)=q e*(D:ℚ) from cap_grid_input_mass_exact q e (hq e).1]
    have hd : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
    rw [mul_div_cancel_right₀ _ hd]
  have hWP : capGridTicketMass P≤2^capGridRationalDrawBudget n (samplingInputDenBits q) :=
    (Nat.le_pow_iff_clog_le (by decide : 1<(2:ℕ))).mpr hBW
  have hGP : G≤2^(samplingCompressionPivotBits (Fintype.card E)*U) := by
    refine hGB.trans ?_
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (sampling_circuit_pivot_power_two _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0<(2:ℕ)))) hLen)
  have hp := Nat.mul_pos hP hG
  have hGridExp : capGridTicketMass P*G≤2^bits := by
    change _≤2^(capGridRationalDrawBudget n (samplingInputDenBits q)+
      samplingCompressionPivotBits (Fintype.card E)*U)
    rw [pow_add]
    exact Nat.mul_le_mul hWP hGP
  have hLog : Nat.clog 2 (capGridTicketMass P*G)≤bits :=
    (Nat.le_pow_iff_clog_le (by decide : 1<(2:ℕ))).mp hGridExp
  obtain ⟨hA,hC,hRead,hExact,_⟩ := cap_sampling_ticket_reader_correct (CapacityMatching ed cap) L hLaw
  refine ⟨L,G,?_,hSize,hLaw,hMarg,hA,hC,hRead,
    (fun e=>(hExact e).trans (congrArg Rat.cast (hMarg e))),?_⟩
  · simp [capGridRunRationalCapacityCompressed,hRun,hComp]
  · have hLog' : (Nat.clog 2 (capGridTicketMass P*G):ℝ)≤(bits:ℝ) := by exact_mod_cast hLog
    have hSize' : (L.length:ℝ)≤((Fintype.card E+1:ℕ):ℝ) := by exact_mod_cast hSize
    have hW (w : ℚ) (hw : w∈L.map Prod.fst) : denominatorGrid (capGridTicketMass P*G) w := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
      exact hGrid a ha
    have HB := grid_fair_sampler_expected_bits (capGridTicketMass P*G) hp (L.map Prod.fst) hW
    simp only [List.length_map] at HB
    apply HB.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hLog' (by norm_num)) hSize' (by positivity) (by positivity)

#print axioms cap_grid_run_rational_compressed_exact_fair
end FKS
