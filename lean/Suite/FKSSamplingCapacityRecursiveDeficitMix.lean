import Suite.FKSSamplingCapacityTrackedDeficitMix
import Suite.FKSSamplingCapacityRecursiveFinalReducedWidths

namespace FKS
open LeanSuite.SamplingThinning
set_option maxHeartbeats 5500000

def SamplingBasicDeficitMixWidth {V E : Type} [DecidableEq V] [Fintype V]
    [LinearOrder E] [Fintype E] (ed : E→Finset V) (q : E→ℚ) (n : ℕ) (W : ℤ) (e₀ : E) : Prop :=
  let N := samplingExplicitFuel n
  let B := samplingExplicitBitCap n
  let γ := samplingGammaRat n
  let y (e : E) := rationalDiscount (ed e).card*q e
  let L : List (SamplingAtom E) := [(1,∅)]
  (∀ T∈samplingReducedLawRoots ed y n B e₀ N L, ∀ e,
    ∀ z∈samplingDeficitAmounts y T γ e,samplingRationalBitsBox W z) ∧
  ∀ z∈samplingSeriesAmounts L (samplingDeterministicRun ed y n B e₀ N L),
    samplingRationalBitsBox W z

def samplingExecBasicDeficitMixWidth (n : ℕ) (W : ℤ) :
    ∀ (F : ℕ) (V E : Type) [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E],
      (E→Finset V)→(E→ℚ)→Prop
  | 0,_,_,_,_,_,_,_,_ => True
  | F+1,V,E,_,_,_,_,ed,q =>
    match samplingPickNearPlane ed q n with
    | none =>
      if H : (Finset.univ : Finset E).Nonempty then
        SamplingBasicDeficitMixWidth ed q n W ((Finset.univ : Finset E).min' H)
      else True
    | some S =>
      let X := {e : E // e∉S}
      samplingExecBasicDeficitMixWidth n W F (Option V) X
        (fun e=>samplingContractPlaneExec ed S e.val) (fun e=>q e.val)


theorem sampling_exec_basic_deficit_mix_width (V₀ E₀ : Type) [Fintype V₀] [Fintype E₀] (n d shell D : ℕ)
    (hn : 2≤n) (hD : 0<D) (hDb : (D:ℤ)≤samplingBasicDenominatorBound V₀ E₀) :
    ∀ (m : ℕ) (V E : Type) [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E],
      Fintype.card E=m → ∀ F : ℕ,∀ (ed : E→Finset V) (x : E→ℝ) (q : E→ℚ),
      Fintype.card E≤n → (∀ e,2≤(ed e).card ∧ (ed e).card≤n) →
      x∈(fracSet ed).extremePoints ℝ → (∀ e,0<x e) → (∀ e,(q e:ℝ)=x e) →
      (∀ e,denominatorGrid D (q e)) →
      samplingExecBasicDeficitMixWidth n ((2:ℤ)^samplingTrackedOrdinaryWidth n (Fintype.card E₀) (Fintype.card V₀) d shell) F V E ed q := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V E _ _ _ _ hCard F ed x q hE hr hx hp hq hqGrid
    cases F with
    | zero => exact True.intro
    | succ F =>
      have hTest := sampling_pick_near_plane_correct ed x q hq hx.1 n
      rw [samplingExecBasicDeficitMixWidth]
      cases hChoice : samplingPickNearPlane ed q n with
      | none =>
        rw [hChoice] at hTest
        by_cases hne : (Finset.univ : Finset E).Nonempty
        · simp only [dif_pos hne]
          let e₀ := (Finset.univ : Finset E).min' hne
          let y (e : E) := rationalDiscount (ed e).card*q e
          have hY (e : E) : denominatorGrid (D*samplingAllRankDen n) (y e)∧0≤y e∧y e≤1 := by
            have hne' : (ed e).Nonempty := Finset.card_pos.mp (by have H := (hr e).1; omega)
            have hD0 : 0≤discount (ed e).card := sampling_discount_nonneg hne'.card_pos
            have hD1 : discount (ed e).card≤1 :=
              (sampling_discount_le (by decide) hne'.card_pos).trans (by norm_num [discount,rankFactor])
            have hYC : (y e:ℝ)=discount (ed e).card*x e := by
              unfold y
              rw [Rat.cast_mul,rationalDiscount_cast,hq]
            have h0 : (0:ℝ)≤(y e:ℝ) := by rw [hYC]; exact mul_nonneg hD0 (hp e).le
            have h1 : (y e:ℝ)≤1 := by
              rw [hYC]
              exact (mul_le_of_le_one_left (hp e).le hD1).trans
                (feasible_coordinate_le_one ed (fun j=>Finset.card_pos.mp (by have H := (hr j).1; omega))
                  x hx.1 e)
            exact ⟨sampling_discount_target_grid _ n D _ hne'.card_pos (hr e).2 (hqGrid e),
              by exact_mod_cast h0,by exact_mod_cast h1⟩
          exact sampling_tracked_actual_deficit_mix V₀ E₀ ed y n d shell D hn hD hDb e₀ hY
        · simp only [dif_neg hne]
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
        have hEd : (fun e : X=>samplingContractPlaneExec ed S e.val)=E' :=
          funext (fun e=>sampling_contract_plane_exec_eq ed S e.val)
        change samplingExecBasicDeficitMixWidth n ((2:ℤ)^samplingTrackedOrdinaryWidth n (Fintype.card E₀) (Fintype.card V₀) d shell) F (Option V) X
          (fun e=>samplingContractPlaneExec ed S e.val) q'
        rw [hEd]
        exact ih (Fintype.card X) hSmall (Option V) X rfl F E' x' q'
          (hSmall.le.trans (hCard ▸ hE)) hR hx' (fun e=>hp e.val) (fun e=>hq e.val)
          (fun e=>hqGrid e.val)



#print axioms sampling_exec_basic_deficit_mix_width
end FKS
