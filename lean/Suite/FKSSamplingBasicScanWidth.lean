import Suite.FKSSamplingPlaneScanArithmeticWidth
import Suite.FKSSamplingExecBasicProof

namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4500000

def samplingBasicScanBox (n D : ℕ) : ℕ :=
  2*n + D*(n+1) + D*n*(2*n+1) + 1000*n^8 + 31*n^3

def samplingPlaneScanLocalAmounts {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]
    (ed : E→Finset V) (q : E→ℚ) (n : ℕ) : List ℚ :=
  ((Finset.univ : Finset E).sort (·≤·)).flatMap fun e =>
    let k := (ed e).card
    let S := samplingPlaneAnchor ed q e
    let ls := S.sort (·≤·)
    [1/(2*(k:ℚ)),samplingRankFactorRat k-∑ g∈S,q g,31*(k:ℚ)^3*samplingPlaneEpsRat n] ++
      (List.range (S.card+1)).map (fun j=>∑ g∈(ls.take j).toFinset,q g)

theorem sampling_plane_scan_local_amounts_width {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]
    (ed : E→Finset V) (q : E→ℚ) (n D : ℕ) (hn : 0<n) (hD : 0<D)
    (hE : Fintype.card E≤n) (hr : ∀ e,0<(ed e).card∧(ed e).card≤n)
    (hq : ∀ e,denominatorGrid D (q e)) (hu : ∀ e,0≤q e∧q e≤1) :
    ∀ z∈samplingPlaneScanLocalAmounts ed q n,samplingRationalBitsBox (samplingBasicScanBox n D:ℕ) z := by
  intro z hz
  obtain ⟨e,_,hz⟩ := List.mem_flatMap.mp hz
  let k := (ed e).card
  let S := samplingPlaneAnchor ed q e
  let ls := S.sort (·≤·)
  have hkn := (hr e).2
  have hk := (hr e).1
  have hSN : S.card≤n := (Finset.card_le_univ _).trans hE
  have H := sampling_plane_scan_arithmetic_width q S k n D hk hn hD hq hu
  change z∈[1/(2*(k:ℚ)),samplingRankFactorRat k-∑ g∈S,q g,31*(k:ℚ)^3*samplingPlaneEpsRat n]++
      (List.range (S.card+1)).map (fun j=>∑ g∈(ls.take j).toFinset,q g) at hz
  rcases List.mem_append.mp hz with hz|hz
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · apply sampling_rat_box_mono _ H.1
      exact_mod_cast (show 2*k≤samplingBasicScanBox n D from by
        unfold samplingBasicScanBox
        have h : 2*k≤2*n := Nat.mul_le_mul_left _ hkn
        omega)
    · apply sampling_rat_box_mono _ H.2.2.1
      have Hcap : D*k*max 1 (k+S.card)≤D*n*(2*n+1) := by
        gcongr
        exact max_le (by omega) (by omega)
      exact_mod_cast (show D*k*max 1 (k+S.card)≤samplingBasicScanBox n D from by
        unfold samplingBasicScanBox; omega)
    · apply sampling_rat_box_mono _ H.2.2.2
      have Hcap : 31*k^3≤31*n^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkn _)
      exact_mod_cast (show max (1000*n^8) (31*k^3)≤samplingBasicScanBox n D from by
        unfold samplingBasicScanBox
        exact max_le (by omega) (by omega))
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    let T := (ls.take j).toFinset
    have hT : T.card≤n := (Finset.card_le_univ _).trans hE
    apply sampling_rat_box_mono _ (H.2.1 T)
    have Hcap : D*max 1 T.card≤D*(n+1) := Nat.mul_le_mul_left _ (max_le (by omega) (by omega))
    exact_mod_cast (show D*max 1 T.card≤samplingBasicScanBox n D from by
      unfold samplingBasicScanBox; omega)

def samplingExecBasicScanAmounts (n : ℕ) :
    ∀ (F : ℕ) (V E : Type) [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E],
      (E→Finset V)→(E→ℚ)→List ℚ
  | 0,_,_,_,_,_,_,_,_ => []
  | F+1,V,E,_,_,_,_,ed,q =>
    samplingPlaneScanLocalAmounts ed q n ++
    match samplingPickNearPlane ed q n with
    | none => []
    | some S =>
      let X := {e : E // e∉S}
      samplingExecBasicScanAmounts n F (Option V) X
        (fun e=>samplingContractPlaneExec ed S e.val) (fun e=>q e.val)

theorem sampling_exec_basic_scan_width (n D : ℕ) (hn : 2≤n) (hD : 0<D) :
    ∀ (m : ℕ) (V E : Type) [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E],
      Fintype.card E=m → ∀ F : ℕ,∀ (ed : E→Finset V) (x : E→ℝ) (q : E→ℚ),
      Fintype.card E≤n → (∀ e,2≤(ed e).card ∧ (ed e).card≤n) →
      x∈(fracSet ed).extremePoints ℝ → (∀ e,0<x e) → (∀ e,(q e:ℝ)=x e) →
      (∀ e,denominatorGrid D (q e)) →
      ∀ z∈samplingExecBasicScanAmounts n F V E ed q,
        samplingRationalBitsBox (samplingBasicScanBox n D:ℕ) z := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V E _ _ _ _ hCard F ed x q hE hr hx hp hq hqGrid
    have hne (e : E) : (ed e).Nonempty :=
      Finset.card_pos.mp ((by decide : 0<2).trans_le (hr e).1)
    have hu (e : E) : 0≤q e∧q e≤1 := by
      have H0 : (0:ℝ)≤(q e:ℝ) := by rw [hq]; exact (hp e).le
      have H1 : (q e:ℝ)≤1 := by rw [hq]; exact feasible_coordinate_le_one ed hne x hx.1 e
      exact ⟨by exact_mod_cast H0,by exact_mod_cast H1⟩
    cases F with
    | zero => simp [samplingExecBasicScanAmounts]
    | succ F =>
      intro z hz
      rw [samplingExecBasicScanAmounts] at hz
      rcases List.mem_append.mp hz with hz|hz
      · exact sampling_plane_scan_local_amounts_width ed q n D (by omega) hD hE
          (fun e=>⟨(hne e).card_pos,(hr e).2⟩) hqGrid hu z hz
      have hTest := sampling_pick_near_plane_correct ed x q hq hx.1 n
      cases hChoice : samplingPickNearPlane ed q n with
      | none => simp [hChoice] at hz
      | some S =>
        rw [hChoice] at hTest hz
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
        change z∈samplingExecBasicScanAmounts n F (Option V) X
            (fun e=>samplingContractPlaneExec ed S e.val) q' at hz
        rw [hEd] at hz
        exact ih (Fintype.card X) hSmall (Option V) X rfl F E' x' q'
          (hSmall.le.trans (hCard ▸ hE)) hR hx' (fun e=>hp e.val) (fun e=>hq e.val)
          (fun e=>hqGrid e.val) z hz

#print axioms sampling_exec_basic_scan_width
end FKS
