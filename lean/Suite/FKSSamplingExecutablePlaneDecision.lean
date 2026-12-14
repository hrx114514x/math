import Suite.FKSSamplingExecutablePlaneScan
import Suite.FKSSamplingRankGrid

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

section
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Every part of the ordinary near-plane detector's geometric test
is finite, with no real-arithmetic or clique-separation oracle. -/
def samplingPlaneIncidenceTest (ed : E→Finset V) (S : Finset E) (k : ℕ) : Prop :=
  let A (e : ↥S) := ed e.val
  let W := usedVertices A
  2≤k ∧ (∀ e : ↥S,(A e).card=k) ∧ Fintype.card ↥S=k*(k-1)+1 ∧
    W.card=k*(k-1)+1 ∧
    (∀ a b : ↥S,a≠b→(A a∩A b).card=1) ∧
    (∀ v∈W,(vertexRow A v).card=k) ∧
    ∀ v∈W,∀ w∈W,v≠w→
      ((Finset.univ : Finset ↥S).filter (fun e=>v∈A e ∧ w∈A e)).card=1

instance samplingPlaneIncidenceTest_decidable (ed : E→Finset V) (S : Finset E) (k : ℕ) :
    Decidable (samplingPlaneIncidenceTest ed S k) := by
  unfold samplingPlaneIncidenceTest
  infer_instance

theorem sampling_plane_incidence_test_iff (ed : E→Finset V) (S : Finset E) (k : ℕ) :
    samplingPlaneIncidenceTest ed S k ↔
      ∃ P : SupportedPlane (fun e : ↥S=>ed e.val) (fun _=>1/(k:ℝ)),P.k=k := by
  classical
  let A (e : ↥S) := ed e.val
  let W := usedVertices A
  constructor
  · intro H
    obtain ⟨hk,hRanks,hLines,hPts,hMeet,hDegree,hPairs⟩ := H
    let P : SupportedPlane A (fun _=>1/(k:ℝ)) :=
      { k := k
        two_le := hk
        rank_exact := hRanks
        weight_exact := fun _=>rfl
        label_count := hLines
        point_count := hPts
        line_intersection := hMeet
        tight_points := fun v hv=>by
          refine ⟨hDegree v hv,?_⟩
          unfold MatroidBounds.rankLoad
          rw [Finset.sum_const,nsmul_eq_mul,hDegree v hv]
          exact (mul_one_div_cancel (by exact_mod_cast (show k≠0 by omega) : (k:ℝ)≠0))
        unique_line := fun v w hv hw hDiff=>by
          obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (hPairs v hv w hw hDiff)
          refine ⟨u,?_,?_⟩
          · have H := Finset.mem_singleton_self u
            rw [← hu] at H
            exact (Finset.mem_filter.mp H).2
          · intro b hb
            have H : b∈(Finset.univ : Finset ↥S).filter (fun e=>v∈A e ∧ w∈A e) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
            rw [hu] at H
            exact Finset.mem_singleton.mp H }
    exact ⟨P,rfl⟩
  · rintro ⟨P,hK⟩
    refine ⟨hK ▸ P.two_le,fun e=>(P.rank_exact e).trans hK,
      by simpa only [hK] using P.label_count,by simpa only [hK] using P.point_count,
      P.line_intersection,fun v hv=>((P.tight_points v hv).1).trans hK,?_⟩
    intro v hv w hw hDiff
    obtain ⟨u,hU,hUni⟩ := P.unique_line v w hv hw hDiff
    apply Finset.card_eq_one.mpr
    refine ⟨u,?_⟩
    ext b
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun h=>hUni b h,fun h=>h.symm ▸ hU⟩

def samplingRankFactorRat (k : ℕ) : ℚ := (k:ℚ)-1+1/(k:ℚ)

def samplingPlaneEpsRat (n : ℕ) : ℚ := 1/(1000*(n:ℚ)^8)

def samplingEligibleAtRank (ed : E→Finset V) (q : E→ℚ) (S : Finset E) (k n : ℕ) : Prop :=
  let β := samplingRankFactorRat k-∑ j∈S,q j
  S.Nonempty ∧ k≤n ∧ samplingPlaneIncidenceTest ed S k ∧
    0≤β ∧ β≤31*(k:ℚ)^3*samplingPlaneEpsRat n

instance samplingEligibleAtRank_decidable (ed : E→Finset V) (q : E→ℚ) (S : Finset E) (k n : ℕ) :
    Decidable (samplingEligibleAtRank ed q S k n) := by
  unfold samplingEligibleAtRank
  infer_instance

theorem sampling_eligible_at_rank_sound (ed : E→Finset V) (x : E→ℝ) (q : E→ℚ)
    (hq : ∀ e,(q e:ℝ)=x e) (S : Finset E) (k n : ℕ) :
    samplingEligibleAtRank ed q S k n ↔
      S.Nonempty ∧ k≤n ∧
      (∃ P : SupportedPlane (fun e : ↥S=>ed e.val) (fun _=>1/(k:ℝ)),P.k=k) ∧
      0≤rankFactor k-∑ j∈S,x j ∧ rankFactor k-∑ j∈S,x j≤31*(k:ℝ)^3*samplingEps n := by
  have hβ : ((samplingRankFactorRat k-∑ j∈S,q j:ℚ):ℝ)=rankFactor k-∑ j∈S,x j := by
    unfold samplingRankFactorRat rankFactor
    push_cast
    simp only [hq]
  have heps : ((31*(k:ℚ)^3*samplingPlaneEpsRat n:ℚ):ℝ)=31*(k:ℝ)^3*samplingEps n := by
    unfold samplingPlaneEpsRat samplingEps
    push_cast
    rfl
  have h0 := (show (0:ℚ)≤samplingRankFactorRat k-∑ j∈S,q j ↔
      (0:ℝ)≤((samplingRankFactorRat k-∑ j∈S,q j:ℚ):ℝ) from by exact_mod_cast Iff.rfl)
  rw [hβ] at h0
  have h1 := (show samplingRankFactorRat k-∑ j∈S,q j≤31*(k:ℚ)^3*samplingPlaneEpsRat n ↔
      ((samplingRankFactorRat k-∑ j∈S,q j:ℚ):ℝ)≤((31*(k:ℚ)^3*samplingPlaneEpsRat n:ℚ):ℝ) from Rat.cast_le.symm)
  rw [hβ,heps] at h1
  unfold samplingEligibleAtRank
  dsimp only
  rw [sampling_plane_incidence_test_iff,h0,h1]
end

#print axioms sampling_eligible_at_rank_sound
end FKS
