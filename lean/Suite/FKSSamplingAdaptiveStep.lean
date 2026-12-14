import Suite.FKSSamplingAdaptiveBacktrack

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingAdaptiveSelectedMove (ed : E→Finset V) (y : E→ℚ) (L : List (SamplingAtom E)) (g : ℚ) (e₀ : E) :
    Option (Finset E) :=
  let d := samplingDeficitMaximum y L g e₀
  let R := samplingSortedClip y L
  let h e := samplingDeficitRat y L g e/d
  let S := samplingExecutableOracleMoves ed h R
  if H : S.Nonempty then some (samplingPickBest h S H) else none

def samplingAdaptiveIncidence (M : Finset E) (e : E) : ℚ := if e∈M then 1 else 0

def samplingAdaptiveStep (ed : E→Finset V) (y : E→ℚ) (L : List (SamplingAtom E)) (g : ℚ) (n B : ℕ) (e₀ : E) :
    Option (ℚ×List (SamplingAtom E)) :=
  let v e := listSampleMarginal e L
  if ∀ e,y e≤v e then some (g,L) else
    match samplingAdaptiveSelectedMove ed y L g e₀ with
    | none => none
    | some M =>
      let D := samplingDeficitMaximum y L g e₀
      let a := samplingAdaptiveIncidence M
      let s := samplingAdaptiveSlope y v a g
      if s<(n:ℚ)*g*D then some (g/2,L) else
        ((samplingAdaptiveBacktrack y v a g B).1).map (fun k=>(g,mixLaw M ((1/2:ℚ)^k) L))

theorem sampling_adaptive_failure_deficit_gt (y : E→ℚ) (L : List (SamplingAtom E))
    (g : ℚ) (e₀ : E) (H : ¬ ∀ e,y e≤listSampleMarginal e L) :
    g<samplingDeficitMaximum y L g e₀ := by
  obtain ⟨e,S⟩ := not_forall.mp H
  have T : g<y e+g-listSampleMarginal e L := by linarith [lt_of_not_ge S]
  exact T.trans_le ((le_max_left _ (0:ℚ)).trans
    (Finset.le_max' (Finset.univ.image (samplingDeficitRat y L g)) (samplingDeficitRat y L g e)
      (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)))

theorem sampling_adaptive_mix_coordinates (ed : E→Finset V) (L : List (SamplingAtom E))
    (M : Finset E) (hL : SamplingListProbability ed L) (hM : Matching ed M) (t : ℚ)
    (T0 : 0≤t) (T1 : t≤1) :
    SamplingListProbability ed (mixLaw M t L) ∧
    (mixLaw M t L).length=L.length+1 ∧
    (fun e=>listSampleMarginal e (mixLaw M t L))=
      (fun e=>(1-t)*listSampleMarginal e L+t*samplingAdaptiveIncidence M e) := by
  have H := mixLaw_probability (Matching ed) M t L hM hL.1 hL.2 T0 T1
  refine ⟨⟨H.1,H.2.1⟩,by simp [mixLaw],?_⟩
  funext e
  change LeanSuite.SamplingThinning.marginal e (mixLaw M t L) =
    (1-t)*LeanSuite.SamplingThinning.marginal e L+t*samplingAdaptiveIncidence M e
  rw [H.2.2]
  by_cases U : e∈M <;> simp [samplingAdaptiveIncidence,U]

#print axioms sampling_adaptive_mix_coordinates
end FKS

namespace FKS
open scoped BigOperators
variable {E : Type} [Fintype E]

theorem sampling_adaptive_potential_monotone (y v : E→ℚ) {g g' : ℚ} (G : g'≤g) :
    samplingAdaptivePotential y v g'≤samplingAdaptivePotential y v g := by
  unfold samplingAdaptivePotential
  apply Finset.sum_le_sum
  intro e _
  apply pow_le_pow_left₀ (le_max_right _ _)
  exact max_le_max_right _ (by linarith)

theorem sampling_adaptive_debit_floor {n g D s t : ℚ} (N : 0<n) (G : 0<g)
    (HD : g≤D) (S : n*g*D≤s) (T : min 1 (s/(2*n))≤t) :
    min (n*g^2) (n*g^4/2)≤t*s := by
  have J : n*g^2≤s := by
    have A := mul_le_mul_of_nonneg_left HD (show 0≤n*g by positivity)
    nlinarith only [S,A]
  have K : 0≤s := (by positivity : 0≤n*g^2).trans J
  by_cases B : s/(2*n)≤1
  · have TT := mul_le_mul_of_nonneg_right (by simpa only [min_eq_right B] using T) K
    have SS := pow_le_pow_left₀ (show 0≤n*g^2 by positivity) J 2
    have NP : 0<2*n := by positivity
    have PP := div_le_div_of_nonneg_right SS NP.le
    calc
      _ ≤ n*g^4/2 := min_le_right _ _
      _ = (n*g^2)^2/(2*n) := by field_simp [N.ne']; ring
      _ ≤ s^2/(2*n) := PP
      _ = (s/(2*n))*s := by ring
      _ ≤ t*s := TT
  · have TT : 1≤t := by simpa only [min_eq_left (le_of_not_ge B)] using T
    exact (min_le_left _ _).trans (J.trans (by simpa using mul_le_mul_of_nonneg_right TT K))

#print axioms sampling_adaptive_potential_monotone
#print axioms sampling_adaptive_debit_floor
end FKS


namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

theorem sampling_adaptive_actual_step_accepts (ed : E→Finset V) (y : E→ℚ) (L : List (SamplingAtom E))
    (M : Finset E) (hL : SamplingListProbability ed L) (hM : Matching ed M) (e₀ : E)
    (g g₀ : ℚ) (G0 : 0<g₀) (G : g₀≤g) (n B : ℕ) (N : 0<n) (hN : Fintype.card E≤n)
    (H : ¬∀ e,y e≤listSampleMarginal e L)
    (HM : samplingAdaptiveSelectedMove ed y L g e₀=some M)
    (B0 : (1/2:ℚ)^B≤g₀^2)
    (S : (n:ℚ)*g*samplingDeficitMaximum y L g e₀≤
      samplingAdaptiveSlope y (fun e=>listSampleMarginal e L) (samplingAdaptiveIncidence M) g) :
    ∃ k≤B, let R := mixLaw M ((1/2:ℚ)^k) L
      samplingAdaptiveStep ed y L g n B e₀=some (g,R) ∧
      SamplingListProbability ed R ∧ R.length=L.length+1 ∧
      samplingAdaptivePotential y (fun e=>listSampleMarginal e R) g≤
        samplingAdaptivePotential y (fun e=>listSampleMarginal e L) g-
          min ((n:ℚ)*g^2) ((n:ℚ)*g^4/2) := by
  let v e := listSampleMarginal e L
  let a := samplingAdaptiveIncidence M
  let D := samplingDeficitMaximum y L g e₀
  let s := samplingAdaptiveSlope y v a g
  have HD : g≤D := (sampling_adaptive_failure_deficit_gt y L g e₀ H).le
  have GP : 0<g := G0.trans_le G
  have NQ : 0<(n:ℚ) := by exact_mod_cast N
  have SJ : (n:ℚ)*g^2≤s := by
    have A := mul_le_mul_of_nonneg_left HD (show 0≤(n:ℚ)*g by positivity)
    nlinarith only [A,S]
  have QB : (1/2:ℚ)^B≤s/(n:ℚ) :=
    B0.trans ((pow_le_pow_left₀ G0.le G 2).trans ((le_div_iff₀ NQ).mpr (by simpa only [mul_comm _ (n:ℚ)] using SJ)))
  have V0 (e : E) : 0≤v e ∧ v e≤1 := actual_sampling_list_marginal_between_zero_one ed L hL.1 hL.2 e
  have A0 (e : E) : 0≤a e ∧ a e≤1 := by
    by_cases K : e∈M <;> simp [a,samplingAdaptiveIncidence,K]
  obtain ⟨k,K,HT,_,LO,HI,A⟩ := sampling_adaptive_backtrack_accepted y v a g n N hN V0 A0 B QB
  let t := (1/2:ℚ)^k
  let R := mixLaw M t L
  obtain ⟨P,LEN,CO⟩ := sampling_adaptive_mix_coordinates ed L M hL hM t (by positivity) HI
  have F := sampling_adaptive_debit_floor NQ GP HD S LO
  refine ⟨k,K,?_,P,LEN,?_⟩
  · unfold samplingAdaptiveStep
    rw [if_neg H,HM]
    change (if s<(n:ℚ)*g*D then _ else _)=_
    rw [if_neg (not_lt_of_ge S),HT]
    rfl
  · change samplingAdaptivePotential y (fun e=>listSampleMarginal e R) g≤_
    rw [CO]
    linarith only [A,F]

theorem sampling_adaptive_actual_step_halves (ed : E→Finset V) (y : E→ℚ) (L : List (SamplingAtom E))
    (M : Finset E) (e₀ : E) (g : ℚ) (n B : ℕ) (G : 0≤g)
    (H : ¬∀ e,y e≤listSampleMarginal e L)
    (HM : samplingAdaptiveSelectedMove ed y L g e₀=some M)
    (S : samplingAdaptiveSlope y (fun e=>listSampleMarginal e L) (samplingAdaptiveIncidence M) g <
      (n:ℚ)*g*samplingDeficitMaximum y L g e₀) :
    samplingAdaptiveStep ed y L g n B e₀=some (g/2,L) ∧
      samplingAdaptivePotential y (fun e=>listSampleMarginal e L) (g/2)≤
        samplingAdaptivePotential y (fun e=>listSampleMarginal e L) g := by
  constructor
  · unfold samplingAdaptiveStep
    rw [if_neg H,HM]
    exact if_pos S
  · exact sampling_adaptive_potential_monotone _ _ (by linarith)

#print axioms sampling_adaptive_actual_step_accepts
#print axioms sampling_adaptive_actual_step_halves
end FKS

