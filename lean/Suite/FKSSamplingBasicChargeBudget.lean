import Suite.FKSSamplingBasicCharge

namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
set_option maxHeartbeats 8000000 in
theorem sampling_exec_basic_charged_budget (n : ℕ) (hn : 2≤n) (vMax : ℕ) :
    ∀ (m : ℕ) (V E : Type) [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E],
      Fintype.card E=m → ∀ F : ℕ,m<F → ∀ (ed : E→Finset V) (x : E→ℝ) (q : E→ℚ),
      Fintype.card V+m≤vMax → m≤n →
      (∀ e,2≤(ed e).card ∧ (ed e).card≤n) →
      x∈(fracSet ed).extremePoints ℝ → (∀ e,0<x e) → (∀ e,(q e:ℝ)=x e) →
      let N := samplingExplicitFuel n
      let B := samplingExplicitBitCap n
      let U := 1+N+n+n*n
      let R := (samplingExecBasicCharged n F V E ed q).2
      let A := n*(2*n+24)+10*n+100+
        (n*(U+1)+n*(3*(U+n)+1)+n*(2*(U+n)+1))
      let Q := n*(n+2*n*vMax+n^2*vMax^2+vMax*vMax*n+n+vMax+4)+
        n*(1+(n+1)*(vMax+1))+4*(U+n)*n*n
      R.ratOps≤(m+1)*A+ (N*(samplingReducedUpdateRatBudget n (1+N) B+(2*(N+1)+B+1))+
        N*(2*(N+1)+B+1)+n*(3*(1+N+n)+1)) ∧
      R.queries≤(m+1)*Q+N*samplingReducedUpdateConflictBudget n (1+N) := by
  classical
  let N := samplingExplicitFuel n
  let B := samplingExplicitBitCap n
  let U := 1+N+n+n*n
  let AP := n*(2*n+24)+10*n+100
  let AR := n*(U+1)+n*(3*(U+n)+1)+n*(2*(U+n)+1)
  let QP := n*(n+2*n*vMax+n^2*vMax^2+vMax*vMax*n+n+vMax+4)
  let QC := n*(1+(n+1)*(vMax+1))
  let QR := 4*(U+n)*n*n
  let A := AP+AR
  let Q := QP+QC+QR
  let AL := N*(samplingReducedUpdateRatBudget n (1+N) B+(2*(N+1)+B+1))+
        N*(2*(N+1)+B+1)+n*(3*(1+N+n)+1)
  let QL := N*samplingReducedUpdateConflictBudget n (1+N)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V E _ _ _ _ hCard F hF ed x q hV hE hr hx hp hq
    change (samplingExecBasicCharged n F V E ed q).2.ratOps≤(m+1)*A+AL ∧
      (samplingExecBasicCharged n F V E ed q).2.queries≤(m+1)*Q+QL
    have hCn := hCard.trans_le hE
    have hVn : Fintype.card V≤vMax := by omega
    have hAP := (sampling_plane_scan_charged_budget ed q).1
    have hQP := (sampling_plane_scan_charged_budget ed q).2
    have hA0 : samplingPlaneScanRatCharge ed q+10*Fintype.card E+100≤AP := by
      calc
        _ ≤Fintype.card E*(2*Fintype.card E+24)+10*Fintype.card E+100 :=
          Nat.add_le_add_right (Nat.add_le_add_right hAP _) _
        _ ≤AP := by dsimp [AP]; gcongr
    have hQ0 : samplingPlaneScanIncidenceCharge ed q≤QP := by
      apply hQP.trans
      dsimp [QP]
      gcongr
    have hQC : Fintype.card E*(1+(Fintype.card E+1)*(Fintype.card V+1))≤QC := by
      dsimp [QC]
      gcongr
    cases F with
    | zero => omega
    | succ F =>
      have hTest := sampling_pick_near_plane_correct ed x q hq hx.1 n
      cases hChoice : samplingPickNearPlane ed q n with
      | none =>
        rw [hChoice] at hTest
        by_cases hne : (Finset.univ : Finset E).Nonempty
        · let e₀ := (Finset.univ : Finset E).min' hne
          let y (e : E) := rationalDiscount (ed e).card*q e
          let R := samplingDeterministicReducedOutputCharged ed y n B N e₀
          have H := sampling_actual_reduced_charged_budget_no_plane ed x q n hn hCn hr hx hp hq hTest e₀
          have HL : R.ratOps≤AL := by
            apply H.2.1.trans
            dsimp [AL]
            unfold samplingReducedUpdateRatBudget samplingOracleMoveBound
            dsimp only
            gcongr
          have HQ : R.conflictChecks≤QL := by
            apply H.2.2.trans
            dsimp [QL]
            unfold samplingReducedUpdateConflictBudget
            dsimp only
            gcongr
          rw [samplingExecBasicCharged,hChoice,dif_pos hne]
          change samplingPlaneScanRatCharge ed q+10*Fintype.card E+100+R.ratOps≤(m+1)*A+AL ∧
            samplingPlaneScanIncidenceCharge ed q+R.conflictChecks≤(m+1)*Q+QL
          have AH : AP≤(m+1)*A := by
            calc
              AP ≤ A := Nat.le_add_right _ _
              _ ≤ (m+1)*A := by simpa using Nat.mul_le_mul_right A (show 1≤m+1 by omega)
          have QH : QP≤(m+1)*Q := by
            calc
              QP ≤ Q := by dsimp [Q]; omega
              _ ≤ (m+1)*Q := by simpa using Nat.mul_le_mul_right Q (show 1≤m+1 by omega)
          exact ⟨Nat.add_le_add (hA0.trans AH) HL,Nat.add_le_add (hQ0.trans QH) HQ⟩
        · rw [samplingExecBasicCharged,hChoice,dif_neg hne]
          have h₁ := Nat.mul_le_mul_right A (show 1≤m+1 by omega)
          have h₂ := Nat.mul_le_mul_right Q (show 1≤m+1 by omega)
          simp only [one_mul] at h₁ h₂
          dsimp [A,Q] at *
          omega
      | some S =>
        rw [hChoice] at hTest
        obtain ⟨hS,k,hkn,⟨P,hK⟩,hβ₀,hβ⟩ : EligibleSamplingPlane ed x n S := hTest
        let X := {e : E // e∉S}
        let E' (e : X) := contractPlaneEdge ed S e.val
        let E'' (e : X) := samplingContractPlaneExec ed S e.val
        let x' (e : X) := x e.val
        let q' (e : X) := q e.val
        have hEd : E''=E' := funext (fun e=>sampling_contract_plane_exec_eq ed S e.val)
        have hk : 2≤k := hK ▸ P.two_le
        have hkr : (2:ℝ)≤k := by exact_mod_cast hk
        have hKp : (0:ℝ)<k := by linarith only [hkr]
        have H := (mul_le_mul_of_nonneg_left hβ hKp.le).trans_lt (samplingEps_plane_scale hk hkn).1
        have hKsmall : (1:ℝ)/(2*(k:ℝ)^2)≤1 := by
          apply (div_le_one (by positivity)).mpr
          nlinarith only [hkr,sq_nonneg ((k:ℝ)-2)]
        have hLeak : (k:ℝ)*(rankFactor k-∑ j∈S,x j)≤1 := H.le.trans hKsmall
        obtain ⟨hx',hLow⟩ := near_plane_contraction_preserves_basic ed x S k P hK hx hp
          (fun e=>(hr e).1) hLeak
        have hSmall : Fintype.card X<m := by
          rw [← hCard,Fintype.card_subtype_compl,Fintype.card_coe]
          have HS := hS.card_pos
          have H := Finset.card_le_univ S
          omega
        have hR (e : X) : 2≤(E' e).card ∧ (E' e).card≤n :=
          ⟨hLow e,(contractPlaneEdge_card_le ed S e.val).trans (hr e.val).2⟩
        have hFX : Fintype.card X<F := by omega
        have hVX : Fintype.card (Option V)+Fintype.card X≤vMax := by
          rw [Fintype.card_option]
          omega
        have hNX : Fintype.card X≤n := by omega
        have Hrec := ih (Fintype.card X) hSmall (Option V) X rfl F hFX E' x' q' hVX hNX
          hR hx' (fun e=>hp e.val) (fun e=>hq e.val)
        let R := samplingExecBasicCharged n F (Option V) X E'' q'
        have hRec : R.2.ratOps≤(Fintype.card X+1)*A+AL ∧ R.2.queries≤(Fintype.card X+1)*Q+QL := by
          unfold R
          rw [hEd]
          exact Hrec
        obtain ⟨L,hRun,hPL,hLen,_,_⟩ := sampling_exec_basic_correct n 0 hn (Fintype.card X)
          (Option V) X rfl F hFX E' x' q' hNX hR hx' (fun e=>hp e.val) (fun e=>hq e.val)
          (fun e=>⟨0,by simp⟩)
        have hLU : L.length≤U := by
          have HH := Nat.mul_le_mul_right n hNX
          dsimp [U]
          omega
        have hRunR : R.1=some L := by
          unfold R
          rw [sampling_exec_basic_charged_result,hEd,hRun]
        let y (e : E) := rationalDiscount (ed e).card*q e
        have hy (e : E) : 0≤y e := by
          have H : (0:ℝ)≤(y e:ℝ) := by
            rw [show (y e:ℝ)=discount (ed e).card*x e by unfold y; rw [Rat.cast_mul,rationalDiscount_cast,hq]]
            exact mul_nonneg (sampling_discount_nonneg (by have ht := (hr e).1; omega)) (hp e).le
          exact_mod_cast H
        have hRestore := sampling_restore_contracted_charged_budget ed S y L n U hCn hLU hy hPL
        have hRquery : 4*(L.length+Fintype.card E)*Fintype.card E*Fintype.card E≤QR := by
          dsimp [QR]
          gcongr
        rw [samplingExecBasicCharged,hChoice]
        change ((match R.1 with | none => _ | some _ => _) : Option (List (SamplingAtom E)) × SamplingBasicCharge).2.ratOps≤_ ∧
          ((match R.1 with | none => _ | some _ => _) : Option (List (SamplingAtom E)) × SamplingBasicCharge).2.queries≤_
        rw [hRunR]
        change samplingPlaneScanRatCharge ed q+10*Fintype.card E+100+R.2.ratOps+
            (samplingRestoreContractedCharged ed S y L).2≤(m+1)*A+AL ∧
          samplingPlaneScanIncidenceCharge ed q+
            Fintype.card E*(1+(Fintype.card E+1)*(Fintype.card V+1))+R.2.queries+
            4*(L.length+Fintype.card E)*Fintype.card E*Fintype.card E≤(m+1)*Q+QL
        have hMA := Nat.mul_le_mul_right A (show Fintype.card X+1≤m by omega)
        have hMQ := Nat.mul_le_mul_right Q (show Fintype.card X+1≤m by omega)
        have hAR : (samplingRestoreContractedCharged ed S y L).2≤AR := hRestore
        have ha : (m+1)*A=m*A+(AP+AR) := by rw [Nat.add_mul,one_mul]
        have hb : (m+1)*Q=m*Q+(QP+QC+QR) := by rw [Nat.add_mul,one_mul]
        rw [ha,hb]
        have ha2 : R.2.ratOps≤m*A+AL := hRec.1.trans (Nat.add_le_add_right hMA _)
        have hb2 : R.2.queries≤m*Q+QL := hRec.2.trans (Nat.add_le_add_right hMQ _)
        constructor
        · omega
        · omega
#print axioms sampling_exec_basic_charged_budget
end FKS
