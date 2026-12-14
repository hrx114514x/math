import Suite.FKSSamplingNearCliqueGeometry
import Suite.FKSSamplingPlaneScales
import Suite.FKSSamplingContractionBasic
import Suite.FKSSamplingPlaneDetection
import Suite.FKSEqualityPlaneReindex

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def EligibleSamplingPlane (ed : E→Finset V) (x : E→ℝ) (n : ℕ) (S : Finset E) : Prop :=
  S.Nonempty ∧ ∃ k≤n,
    (∃ P : SupportedPlane (fun e : ↥S => ed e.val) (fun _ => 1/(k:ℝ)), P.k=k) ∧
    0≤rankFactor k-∑ e∈S,x e ∧
    rankFactor k-∑ e∈S,x e≤31*(k:ℝ)^3*samplingEps n

def IsIntersectingSubset (ed : E→Finset V) (Q : Finset E) : Prop :=
  ∀ e∈Q,∀ f∈Q,(ed e∩ed f).Nonempty

def HasReducedSamplingGap (ed : E→Finset V) (x : E→ℝ) (n : ℕ) : Prop :=
  ∀ Q,IsIntersectingSubset ed Q → (∑ e∈Q,edgeMass ed x e)≤1-samplingEps n

theorem positive_basic_no_parallel (ed : E→Finset V) (x : E→ℝ)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hxp : ∀ e,0<x e) :
    Function.Injective ed := by
  intro e f H
  apply (feasible_all_columns_independent ed x hx hxp).injective
  funext v
  simp [incidence,H]

theorem near_subset_gives_eligible_plane (ed : E→Finset V) (x : E→ℝ) (n : ℕ)
    (hn : 2≤n) (hr : ∀ e,2≤(ed e).card ∧ (ed e).card≤n)
    (hInj : Function.Injective ed) (hx : Feasible ed x)
    (Q : Finset E) (hQ : IsIntersectingSubset ed Q)
    (hY : 1-samplingEps n≤∑ e∈Q,edgeMass ed x e) :
    ∃ S⊆Q,EligibleSamplingPlane ed x n S := by
  classical
  obtain ⟨hε,hε'⟩ := samplingEps_small n hn
  have hQn : Q.Nonempty := by
    by_contra H
    rw [Finset.not_nonempty_iff_eq_empty.mp H,Finset.sum_empty] at hY
    linarith only [hY,hε']
  let F := ↥Q
  let e' (e : F) := ed e.val
  let x' (e : F) := x e.val
  obtain ⟨e₀,he₀,hK0⟩ := Finset.exists_min_image Q (fun e => (ed e).card) hQn
  let k := (ed e₀).card
  have hk : 2≤k := (hr e₀).1
  have hkN : k≤n := (hr e₀).2
  have hmin (e : F) : k≤(e' e).card := hK0 e.val e.property
  have he (e : F) : (e' e).Nonempty := Finset.card_pos.mp (by
    change 0<(ed e.val).card
    have H := (hr e.val).1
    omega)
  have hY' : 1-samplingEps n≤∑ e : F,edgeMass e' x' e := by
    change 1-samplingEps n≤∑ e : F, edgeMass ed x e.val
    rwa [← Finset.sum_subtype Q (fun _ => Iff.rfl) (edgeMass ed x)]
  have hGeom := near_clique_rigidity e' x' (⟨e₀,he₀⟩ : F) he
    (plane_finset_restricted_feasible ed x Q hx) (fun _ _ H => Subtype.ext (hInj H))
    (fun i j => hQ i.val i.property j.val j.property) k hk rfl hmin
    (samplingEps n) hε.le hε' (samplingEps_plane_scale hk hkN).2 hY'
  let T := minRankSet e' k
  let S := Q.filter (fun e => (ed e).card=k)
  obtain ⟨⟨P,hPk⟩,hB0,hB⟩ := hGeom
  let A : ↥S ≃ ↥T :=
    { toFun := fun e => ⟨⟨e.val,(Finset.mem_filter.mp e.property).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp e.property).2⟩⟩
      invFun := fun e => ⟨e.val.val,Finset.mem_filter.mpr
        ⟨e.val.property,(Finset.mem_filter.mp e.property).2⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  have Hsum : (∑ e∈T,x' e)=∑ e∈S,x e := by
    have hA : (∑ e : ↥S,x e.val)=∑ e : ↥T, x' e.val :=
      Fintype.sum_equiv A _ _ (fun e => rfl)
    rw [Finset.sum_subtype T (fun _ => Iff.rfl) x',Finset.sum_subtype S (fun _ => Iff.rfl) x]
    exact hA.symm
  rw [Hsum] at hB0 hB
  have H0 : e₀∈S := Finset.mem_filter.mpr ⟨he₀,rfl⟩
  refine ⟨S,Finset.filter_subset _ _,⟨e₀,H0⟩, k,hkN,?_,hB0,hB⟩
  exact ⟨P.reindex _ _ A,hPk⟩

theorem no_eligible_plane_gives_reduced_gap (ed : E→Finset V) (x : E→ℝ) (n : ℕ)
    (hn : 2≤n) (hr : ∀ e,2≤(ed e).card ∧ (ed e).card≤n)
    (hInj : Function.Injective ed) (hx : Feasible ed x) (hNo : ¬∃ S,EligibleSamplingPlane ed x n S) :
    HasReducedSamplingGap ed x n := by
  intro Q hQ
  by_contra! H
  obtain ⟨S,_,hS⟩ := near_subset_gives_eligible_plane ed x n hn hr hInj hx Q hQ H.le
  exact hNo ⟨S,hS⟩

#print axioms near_subset_gives_eligible_plane
#print axioms no_eligible_plane_gives_reduced_gap
end
end FKS
