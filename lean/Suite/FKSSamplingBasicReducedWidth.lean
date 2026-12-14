import Suite.FKSSamplingActualReducedRootsWidth
import Suite.FKSSamplingExecBasicProof
namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000

/-- Genuine reduced-leaf bit envelope, without making any assumptions of
the path observer. The actual no-plane theorem proves it when reached. -/
def SamplingBasicReducedWidth {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]
    (ed : E→Finset V) (q : E→ℚ) (n D : ℕ) (e₀ : E) : Prop :=
    let N := samplingExplicitFuel n
    let B := samplingExplicitBitCap n
    let γ := samplingGammaRat n
    let a := samplingKappaRat n/(n:ℚ)
    let G := 2^(B*N)*(D*samplingAllRankDen n*γ.den)
    let y (e : E) := rationalDiscount (ed e).card*q e
    let L₀ : List (SamplingAtom E) := [(1,∅)]
    ∀ T∈samplingReducedLawRoots ed y n B e₀ N L₀,
      let δ := samplingDeficitMaximum y T γ e₀
      let h (e : E) := samplingDeficitRat y T γ e/δ
      (∀ p∈T,denominatorGrid G p.1) ∧
      (∀ q∈(samplingHalvingsCharged (a*δ) B).2.2,denominatorGrid (a.den*G) q∧0≤q∧q≤2) ∧
      (¬δ≤γ/2 →
      ∃ P : ℕ,0<P∧P≤2*G ∧
        (∀ e,0≤h e∧h e≤1∧denominatorGrid P (h e)) ∧
        (∀ τ∈samplingRatThresholds h,denominatorGrid P τ∧0≤τ∧τ≤(Fintype.card E+1:ℕ)) ∧
        (∀ m : Finset E,(samplingRatPrice h m).den≤P ∧
          0≤(samplingRatPrice h m).num ∧ (samplingRatPrice h m).num≤(m.card*P:ℕ)) ∧
        ∀ q∈(samplingSortedClipCharged y T).amounts,denominatorGrid G q∧0≤q∧q≤1)

def samplingExecBasicReducedWidth (n D : ℕ) :
    ∀ (F : ℕ) (V E : Type) [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E],
      (E→Finset V)→(E→ℚ)→Prop
  | 0,_,_,_,_,_,_,_,_ => True
  | F+1,V,E,_,_,_,_,ed,q =>
    match samplingPickNearPlane ed q n with
    | none =>
      if H : (Finset.univ : Finset E).Nonempty then
        SamplingBasicReducedWidth ed q n D ((Finset.univ : Finset E).min' H)
      else True
    | some S =>
      let X := {e : E // e∉S}
      samplingExecBasicReducedWidth n D F (Option V) X
        (fun e=>samplingContractPlaneExec ed S e.val) (fun e=>q e.val)

theorem sampling_exec_basic_reduced_width (n D : ℕ) (hn : 2≤n) (hD : 0<D) :
    ∀ (m : ℕ) (V E : Type) [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E],
      Fintype.card E=m → ∀ F : ℕ,∀ (ed : E→Finset V) (x : E→ℝ) (q : E→ℚ),
      Fintype.card E≤n → (∀ e,2≤(ed e).card ∧ (ed e).card≤n) →
      x∈(fracSet ed).extremePoints ℝ → (∀ e,0<x e) → (∀ e,(q e:ℝ)=x e) →
      (∀ e,denominatorGrid D (q e)) →
      samplingExecBasicReducedWidth n D F V E ed q := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V E _ _ _ _ hCard F ed x q hE hr hx hp hq hqGrid
    cases F with
    | zero => exact True.intro
    | succ F =>
      have hTest := sampling_pick_near_plane_correct ed x q hq hx.1 n
      rw [samplingExecBasicReducedWidth]
      cases hChoice : samplingPickNearPlane ed q n with
      | none =>
        rw [hChoice] at hTest
        by_cases hne : (Finset.univ : Finset E).Nonempty
        · simp only [dif_pos hne]
          exact sampling_actual_reduced_roots_operation_width ed x q n D hn hD hE hr hx hp hq hTest
            hqGrid ((Finset.univ : Finset E).min' hne)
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
        change samplingExecBasicReducedWidth n D F (Option V) X
          (fun e=>samplingContractPlaneExec ed S e.val) q'
        rw [hEd]
        exact ih (Fintype.card X) hSmall (Option V) X rfl F E' x' q'
          (hSmall.le.trans (hCard ▸ hE)) hR hx' (fun e=>hp e.val) (fun e=>hq e.val)
          (fun e=>hqGrid e.val)

#print axioms sampling_exec_basic_reduced_width
end FKS
