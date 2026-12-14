import Suite.FKSSamplingExecBasicProof
import Suite.FKSSamplingContractedRestoreWidth

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 5300000
set_option linter.unusedSectionVars false

/-- Observed restoration/clipping arithmetic on the actual recursive
plane chain. Observe the child lists returned by the literal executable. -/
def samplingExecBasicRestoreAmounts (n : ℕ) :
    ∀ (F : ℕ) (V E : Type) [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E],
      (E→Finset V)→(E→ℚ)→List ℚ
  | 0,_,_,_,_,_,_,_,_ => []
  | F+1,V,E,_,_,_,_,ed,q =>
    let y (e : E) := rationalDiscount (ed e).card*q e
    match samplingPickNearPlane ed q n with
    | none => []
    | some S =>
      let X := {e : E // e∉S}
      let ed' (e : X) := samplingContractPlaneExec ed S e.val
      let q' (e : X) := q e.val
      samplingExecBasicRestoreAmounts n F (Option V) X ed' q' ++
      (match samplingExecBasic n F (Option V) X ed' q' with
        | none => []
        | some L => samplingRestoreContractedAmounts ed S y L)

noncomputable section
/-- All actual reverse-contraction fills and one-sided clips stay in the
same exact grid as the laws of the basic recursive program. -/
theorem sampling_exec_basic_restore_width
    (n D : ℕ) (hn : 2≤n) :
    ∀ (m : ℕ) (V E : Type) [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E],
      Fintype.card E=m → ∀ F : ℕ,m<F → ∀ (ed : E→Finset V) (x : E→ℝ) (q : E→ℚ),
      Fintype.card E≤n → (∀ e,2≤(ed e).card ∧ (ed e).card≤n) →
      x∈(fracSet ed).extremePoints ℝ → (∀ e,0<x e) → (∀ e,(q e:ℝ)=x e) →
      (∀ e,denominatorGrid D (q e)) →
      ∃ L : List (SamplingAtom E), samplingExecBasic n F V E ed q=some L ∧
        SamplingListProbability ed L ∧ L.length≤1+samplingExplicitFuel n+n+m*n ∧
        (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
        (∀ a∈L,denominatorGrid (2^(samplingExplicitBitCap n*samplingExplicitFuel n)*(D*samplingAllRankDen n)) a.1) ∧
        ∀ z∈samplingExecBasicRestoreAmounts n F V E ed q,
          denominatorGrid (2^(samplingExplicitBitCap n*samplingExplicitFuel n)*(D*samplingAllRankDen n)) z∧
            0≤z∧z≤1 := by
  classical
  let N := samplingExplicitFuel n
  let B := samplingExplicitBitCap n
  have hExp := sampling_explicit_bit_cap_correct n hn
  obtain ⟨_,_,_,hFuel⟩ := sampling_explicit_fuel_polynomial
  have hCut := (hFuel n hn).2
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V E _ _ _ _ hCard F hF ed x q hE hr hx hp hq hqGrid
    let G := D*samplingAllRankDen n
    let Dfinal := 2^(B*N)*G
    let y (e : E) := rationalDiscount (ed e).card*q e
    have hne (e : E) : (ed e).Nonempty :=
      Finset.card_pos.mp ((by decide : 0<2).trans_le (hr e).1)
    have hy (e : E) : (y e:ℝ)=edgeMass ed x e := by
      unfold y edgeMass
      rw [Rat.cast_mul,rationalDiscount_cast,hq]
    have hYgrid (e : E) : denominatorGrid G (y e) :=
      sampling_discount_target_grid (ed e).card n D (q e) (hne e).card_pos (hr e).2 (hqGrid e)
    have hYfgrid (e : E) : denominatorGrid Dfinal (y e) :=
      denominatorGrid_multiple (Nat.dvd_mul_left _ _) (hYgrid e)
    cases F with
    | zero => omega
    | succ F =>
      have hTest := sampling_pick_near_plane_correct ed x q hq hx.1 n
      cases hChoice : samplingPickNearPlane ed q n with
      | some S =>
        rw [hChoice] at hTest
        obtain ⟨hS,k,hkn,⟨P,hK⟩,hβ₀,hβ⟩ : EligibleSamplingPlane ed x n S := hTest
        let X := {e : E // e∉S}
        let E' (e : X) := contractPlaneEdge ed S e.val
        let x' (e : X) := x e.val
        let q' (e : X) := q e.val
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
        obtain ⟨L,hRun,hP,hLen,hMass,hGrid,hSubWidths⟩ := ih (Fintype.card X) hSmall (Option V) X rfl F hFX E' x' q' 
          (hSmall.le.trans (hCard ▸ hE)) hR hx' (fun e=>hp e.val) (fun e=>hq e.val) (fun e=>hqGrid e.val)
        have hOld (e : X) : (listSampleMarginal e L:ℝ)=discount (E' e).card*x e.val := by
          rw [hMass,Rat.cast_mul,rationalDiscount_cast]
          exact congrArg ((discount (E' e).card)*·) (hq e.val)
        have hLine (e : E) (he : e∈S) : (k:ℝ)*(rankFactor k-∑ j∈S,x j)≤edgeMass ed x e := by
          let edS (i : ↥S) := ed i.val
          let xS (i : ↥S) := x i.val
          have hEq : (∑ i : ↥S,xS i)=∑ i∈S,x i := (Finset.sum_subtype S (fun _=>Iff.rfl) x).symm
          have HC := actual_plane_leak_below_each_line edS xS k n
            (plane_finset_restricted_feasible ed x S hx.1) P hK hkn (by rwa [hEq]) (by rwa [hEq]) ⟨e,he⟩
          rw [hEq] at HC
          exact HC.le
        let M := samplingRestoreContractedList ed S y L
        obtain ⟨Hlaw,Hlen,Hmarg,Hgrid⟩ := sampling_restore_contracted_list_correct ed x S k hx.1 hne hS
          P hK L y hP hOld hy hLine
        change M.length≤L.length+Fintype.card E at Hlen
        have hBudget : (Fintype.card X)*n+n≤m*n := by
          have H := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hSmall)
          simpa only [Nat.succ_mul] using H
        have hEd : (fun e : X=>samplingContractPlaneExec ed S e.val)=E' :=
          funext (fun e=>sampling_contract_plane_exec_eq ed S e.val)
        have hRun' : samplingExecBasic n F (Option V) X
            (fun e : X=>samplingContractPlaneExec ed S e.val) q'=some L := by rw [hEd]; exact hRun
        refine ⟨M,?_,Hlaw,by omega,Hmarg,Hgrid Dfinal hYfgrid hGrid,?_⟩
        · rw [samplingExecBasic,hChoice]
          change Option.map (samplingRestoreContractedList ed S y)
            (samplingExecBasic n F (Option V) X (fun e : X=>samplingContractPlaneExec ed S e.val) q')=some M
          rw [hRun']
          rfl
        · intro z hz
          rw [samplingExecBasicRestoreAmounts,hChoice] at hz
          change z∈samplingExecBasicRestoreAmounts n F (Option V) X
              (fun e : X=>samplingContractPlaneExec ed S e.val) q' ++
            (match samplingExecBasic n F (Option V) X
              (fun e : X=>samplingContractPlaneExec ed S e.val) q' with
              | none => []
              | some L => samplingRestoreContractedAmounts ed S y L) at hz
          rw [hRun'] at hz
          change z∈samplingExecBasicRestoreAmounts n F (Option V) X
              (fun e : X=>samplingContractPlaneExec ed S e.val) q' ++
            samplingRestoreContractedAmounts ed S y L at hz
          rcases List.mem_append.mp hz with hz|hz
          · rw [hEd] at hz
            exact hSubWidths z hz
          · have hy1 (e : E) : y e≤1 := by
              have hX : x e≤1 := feasible_coordinate_le_one ed hne x hx.1 e
              have hD1 : discount (ed e).card≤1 :=
                (sampling_discount_le (by decide) (hne e).card_pos).trans
                  (by norm_num [discount,rankFactor])
              have H : (y e:ℝ)≤1 := by
                rw [hy]
                exact (mul_le_of_le_one_left (hx.1.1 e) hD1).trans hX
              exact_mod_cast H
            exact sampling_restore_contracted_amounts_width ed x S k hx.1 hne hS P hK L y
              hP hOld hy hLine Dfinal (fun e=>⟨hYfgrid e,hy1 e⟩) hGrid z hz
      | none =>
        rw [hChoice] at hTest
        have hP : ¬∃ S,EligibleSamplingPlane ed x n S := hTest
        by_cases hNonempty : (Finset.univ : Finset E).Nonempty
        · let e₀ := (Finset.univ : Finset E).min' hNonempty
          let v₀ := (hne e₀).choose
          have hInj := positive_basic_no_parallel ed x hx hp
          have hRed := no_eligible_plane_gives_reduced_gap ed x n hn hr hInj hx.1 hP
          have hyB (e : E) : 0≤y e ∧ y e≤1 := by
            have hD : 0≤discount (ed e).card := sampling_discount_nonneg (hne e).card_pos
            have hD1 : discount (ed e).card≤1 :=
              (sampling_discount_le (by decide) (hne e).card_pos).trans (by norm_num [discount,rankFactor])
            obtain ⟨v,hv⟩ := hne e
            have hX := (Finset.single_le_sum (fun f _=>hx.1.1 f)
              (show e∈vertexRow ed v from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)).trans (hx.1.2 v)
            have h₀ : (0:ℝ)≤(y e:ℝ) := by rw [hy]; exact mul_nonneg hD (hx.1.1 e)
            have h₁ : (y e:ℝ)≤1 := by
              rw [hy]
              simpa only [one_mul] using mul_le_mul hD1 hX (hx.1.1 e) (by norm_num : (0:ℝ)≤1)
            exact ⟨by exact_mod_cast h₀,by exact_mod_cast h₁⟩
          let M := samplingDeterministicReducedOutput ed y n B N e₀
          obtain ⟨HL,HLen,HM,_,_⟩ := sampling_deterministic_reduced_exact ed x y n N B hn e₀ v₀
            hE hy hyB hRed hne hx hp hInj (fun e=>(hr e).1) hExp hCut
          have HB := sampling_deterministic_reduced_fixed_grid ed x y n N B G hn e₀ v₀ hE hy
            hyB hRed hne hx hp hInj (fun e=>(hr e).1) hExp hYgrid
          change M.length≤1+N+Fintype.card E at HLen
          refine ⟨M,?_,HL,by omega,HM,HB,?_⟩
          · rw [samplingExecBasic,hChoice,dif_pos hNonempty]
          · simp [samplingExecBasicRestoreAmounts,hChoice]
        · let M : List (SamplingAtom E) := [(1,∅)]
          have HM : SamplingListProbability ed M := by
            constructor
            · intro a ha
              have H : a=(1,∅) := List.mem_singleton.mp ha
              subst a
              refine ⟨by norm_num,?_⟩
              intro i hi
              exact (Finset.not_mem_empty i hi).elim
            · norm_num [M,samplingListMass,total]
          refine ⟨M,?_,HM,by simp [M] <;> omega,fun e=>(hNonempty ⟨e,Finset.mem_univ e⟩).elim,?_,?_⟩
          · rw [samplingExecBasic,hChoice,dif_neg hNonempty]
          ·
            intro a ha
            have H : a=(1,∅) := List.mem_singleton.mp ha
            subst a
            refine ⟨(Dfinal:ℤ),?_⟩
            change (1:ℚ)*(Dfinal:ℚ)=((Dfinal:ℤ):ℚ)
            simp
          · simp [samplingExecBasicRestoreAmounts,hChoice]


#print axioms sampling_exec_basic_restore_width
end
end FKS
