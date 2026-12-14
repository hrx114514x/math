import Suite.FKSSamplingListLawBridge
import Suite.SamplingOracleNormalization

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1550000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

abbrev listSampleMarginal := @LeanSuite.SamplingThinning.marginal

def actualListClip (y : E→ℚ) (L : List (SamplingAtom E)) : List (SamplingAtom E) := open Classical in
  LeanSuite.SamplingThinning.thinMany (fun e=>min (y e) (listSampleMarginal e L))
    (Finset.univ : Finset E).toList L

theorem actual_list_clip_properties (ed : E→Finset V) (L : List (SamplingAtom E)) (y : E→ℚ)
    (hL : LeanSuite.SamplingThinning.admissible (Matching ed) L) (h1 : samplingListMass L=1)
    (hy : ∀ e,0≤y e) :
    let R := actualListClip y L
    LeanSuite.SamplingThinning.admissible (Matching ed) R ∧ samplingListMass R=1 ∧
      (∀ e,listSampleMarginal e R=min (y e) (listSampleMarginal e L)) ∧
      R.length≤L.length+Fintype.card E := by
  classical
  intro R
  have H := LeanSuite.SamplingThinning.thinMany_exact
    (fun e=>min (y e) (listSampleMarginal e L)) (Matching ed) (sampling_matching_erase ed)
    (Finset.univ : Finset E).toList L hL (fun e _=>
      ⟨le_min (hy e) (actual_sampling_list_marginal_between_zero_one ed L hL h1 e).1,min_le_right _ _⟩)
  refine ⟨H.1,H.2.1.trans h1,?_,?_⟩
  · intro e
    simpa only [Finset.mem_toList,Finset.mem_univ,if_true] using H.2.2.1 e
  · simpa only [Finset.length_toList,Finset.card_univ] using H.2.2.2

/-- The actual gain oracle for one rational-law update. It enumerates
tested moves on the temporarily clipped rational list, and then
certifies the same move's objective on the original list. -/
theorem actual_rational_update_oracle (ed : E→Finset V) (x : E→ℝ)
    (y : E→ℚ) (L : List (SamplingAtom E)) (n : ℕ) (hn : 2≤n)
    (hnE : Fintype.card E≤n) (hY : ∀ i, (y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i)
    (hL : LeanSuite.SamplingThinning.admissible (Matching ed) L) (h1 : samplingListMass L=1)
    (hRed : HasReducedSamplingGap ed x n) (hne : ∀ e,(ed e).Nonempty)
    (γ D : ℚ) (hγ : 0≤γ) (hΔ : 0<D) (g : E)
    (hdMax : ∀ i,max (y i+γ-listSampleMarginal i L) 0≤D)
    (hdG : max (y g+γ-listSampleMarginal g L) 0=D)
    (hBudget : (n:ℝ)*γ≤samplingLambda n/2)
    (hStable : ∀ h : E→ℝ, ActualSamplingStableComparison ed h (actualSamplingListLaw (actualListClip y L)) n) :
    let N := actualListClip y L
    let h (e : E) : ℝ := ((max (y e+γ-listSampleMarginal e L) 0/D : ℚ) : ℝ)
    ∃ M∈samplingMoveEnumeration ed h (actualSamplingListLaw N), Matching ed M ∧
      (samplingLambda n/2)*(D:ℝ) ≤ ∑ e,
        LeanSuite.SamplingProgress.deficit (fun i=>(y i:ℝ)) (fun i=>(listSampleMarginal i L:ℝ)) γ e*
          ((if e∈M then 1 else 0)-(listSampleMarginal e L:ℝ)) := by
  classical
  let Y (i : E) : ℝ := y i
  let O (i : E) : ℝ := listSampleMarginal i L
  let R := actualListClip y L
  let d := LeanSuite.SamplingProgress.deficit Y O γ
  let h (e : E) : ℝ := ((max (y e+γ-listSampleMarginal e L) 0/D : ℚ) : ℝ)
  have HD : 0<(D:ℝ) := by exact_mod_cast hΔ
  have hd (e : E) : h e=d e/(D:ℝ) := by
    simp [h,d,LeanSuite.SamplingProgress.deficit,Y,O,Rat.cast_max]
  have hdom (e : E) : d e≤(D:ℝ) := by
    simpa only [d,LeanSuite.SamplingProgress.deficit,Y,O,Rat.cast_max,Rat.cast_sub,Rat.cast_add,Rat.cast_zero]
      using (show ((max (y e+γ-listSampleMarginal e L) 0:ℚ):ℝ)≤D by exact_mod_cast hdMax e)
  have hgD : d g=(D:ℝ) := by
    simpa only [d,LeanSuite.SamplingProgress.deficit,Y,O,Rat.cast_max,Rat.cast_sub,Rat.cast_add,Rat.cast_zero]
      using (show ((max (y g+γ-listSampleMarginal g L) 0:ℚ):ℝ)=D by exact_mod_cast hdG)
  have hh (e : E) : 0≤h e := by rw [hd]; exact div_nonneg (le_max_right _ _) HD.le
  have hh1 (e : E) : h e≤1 := by rw [hd]; exact (div_le_one HD).mpr (hdom e)
  have hG : h g=1 := by rw [hd,hgD,div_self HD.ne']
  obtain ⟨hV,hT,hMarg,hLen⟩ := actual_list_clip_properties ed L y hL h1 hy
  have hLaw := actual_sampling_list_is_law ed R hV hT
  have hm (m : Finset E) (_ : 0<actualSamplingListLaw R m) : m.card≤n :=
    (Finset.card_le_card (Finset.subset_univ m)).trans (by simpa using hnE)
  have hc (e : E) : marginal (actualSamplingListLaw R) e=min (Y e) (O e) := by
    rw [actual_sampling_list_law_marginal]
    change (listSampleMarginal e (actualListClip y L):ℝ)=_
    rw [hMarg]
    simp [Y,O,Rat.cast_min]
  have hMarg' (e : E) : marginal (actualSamplingListLaw R) e≤edgeMass ed x e := by
    rw [hc,← hY]
    exact min_le_left _ _
  obtain ⟨M,hM,hMat,HG⟩ := actual_sampling_enumerated_progress ed h x (actualSamplingListLaw R)
    n hn hLaw hm hh hh1 hne g hG hMarg' hRed (hStable h)
  let a (e : E) : ℝ := if e∈M then 1 else 0
  have hScore : samplingPrice h M=∑ e,h e*a e := by
    unfold samplingPrice a
    simp only [mul_ite,mul_one,mul_zero]
    rw [← Finset.sum_filter]
    simp
  rw [hScore] at HG
  simp_rw [hc] at HG
  have HG' : samplingLambda n<∑ e,(d e/(D:ℝ))*(a e-min (Y e) (O e)) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← hd]
    linarith only [HG]
  have HDNE : (Fintype.card E:ℝ)≤n := by exact_mod_cast hnE
  exact ⟨M,hM,hMat,LeanSuite.SamplingProgress.clipped_price_gain Y O a
    (by exact_mod_cast hγ) HD hdom HDNE hBudget HG'⟩

#print axioms actual_list_clip_properties
#print axioms actual_rational_update_oracle
end
end FKS
