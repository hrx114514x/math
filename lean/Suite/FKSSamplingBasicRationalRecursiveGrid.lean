import Suite.FKSSamplingDeterministicFixedGrid
import Suite.FKSSamplingPlaneListLift
import Suite.FKSSamplingExecutablePlaneScan
import Suite.FKSSamplingRankGrid
import Suite.FKSSamplingContractionBasic

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 3700000
set_option linter.unusedSectionVars false
noncomputable section

/-- Exact rational basic-support sampling, including actual sparse
list clipping, plane contraction and deterministic restoration.
One fixed common bit grid serves every stage of this recursion. -/
theorem ordinary_basic_rational_list_grid
    (n N B D : ℕ) (hn : 2≤n)
    (hExp : (1/2:ℚ)^B≤samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)))
    (hCut : Real.log (16*(n:ℝ)/(samplingGammaRat n:ℝ)^2)≤
      (N:ℝ)*((samplingKappaRat n:ℝ)^2/(2*(n:ℝ)^2))) :
    ∀ (m : ℕ) (V E : Type) [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E],
      Fintype.card E=m → ∀ (ed : E→Finset V) (x : E→ℝ) (q : E→ℚ),
      Fintype.card E≤n → (∀ e,2≤(ed e).card ∧ (ed e).card≤n) →
      x∈(fracSet ed).extremePoints ℝ → (∀ e,0<x e) → (∀ e,(q e:ℝ)=x e) →
      (∀ e,denominatorGrid D (q e)) →
      ∃ L : List (SamplingAtom E), SamplingListProbability ed L ∧ L.length≤1+N+n+m*n ∧
        (∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e) ∧
        ∀ a∈L,denominatorGrid (2^(B*N)*(D*samplingAllRankDen n)) a.1 := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V E _ _ _ _ hCard ed x q hE hr hx hp hq hqGrid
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
    by_cases hP : ∃ S,EligibleSamplingPlane ed x n S
    · obtain ⟨S,hS,k,hkn,⟨P,hK⟩,hβ₀,hβ⟩ := hP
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
      obtain ⟨L,hP,hLen,hMass,hGrid⟩ := ih (Fintype.card X) hSmall (Option V) X rfl E' x' q'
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
      refine ⟨M,Hlaw,by omega,Hmarg,?_⟩
      exact Hgrid Dfinal hYfgrid hGrid
    · by_cases hNonempty : Nonempty E
      · let e₀ := hNonempty.some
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
        exact ⟨M,HL,by omega,HM,HB⟩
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
        refine ⟨M,HM,by simp [M] <;> omega,fun e=>(hNonempty ⟨e⟩).elim,?_⟩
        intro a ha
        have H : a=(1,∅) := List.mem_singleton.mp ha
        subst a
        refine ⟨(Dfinal:ℤ),?_⟩
        change (1:ℚ)*(Dfinal:ℚ)=((Dfinal:ℤ):ℚ)
        simp

#print axioms ordinary_basic_rational_list_grid
end
end FKS
