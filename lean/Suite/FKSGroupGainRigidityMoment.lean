import Suite.FKSSamplingNearCliqueMass
import Suite.FKSGroupGainStaticMargin

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainRigidityUnused (ed : E→Finset V) (x : E→ℝ) : ℝ :=
  ∑ e, (discount (ed e).card*edgeMass ed x e)*
    ∑ v∈ed e,(1-∑ f∈vertexRow ed v,x f)

def gainRigidityRankLoss (ed : E→Finset V) (x : E→ℝ) : ℝ :=
  ∑ e,∑ f,rankExcess (ed e).card (ed f).card/2 * edgeMass ed x e * edgeMass ed x f

theorem gain_overlap_load_exact (ed : E→Finset V) (x : E→ℝ) (e : E) :
    (∑ f,overlap ed e f*x f)=∑ v∈ed e,∑ f∈vertexRow ed v,x f := by
  classical
  calc
    _ = ∑ f : E,∑ v∈ed e,if v∈ed f then x f else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.sum_filter]
      simp [overlap,Finset.filter_mem_eq_inter,nsmul_eq_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [vertexRow,Finset.sum_filter]

/-- Keep both nonnegative terms lost in the preliminary moment bound:
the unordered rank-pair penalty and actual unused vertex capacity.
This is (B), in unnormalized variables. -/
theorem gain_rigidity_moment_unused (ed : E→Finset V) (x : E→ℝ)
    (hx : Feasible ed x) (hne : ∀ e,(ed e).Nonempty)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty) :
    Moments ed (edgeMass ed x)+gainRigidityRankLoss ed x+gainRigidityUnused ed x≤
       ∑ e,(1+starSurcharge ((ed e).card:ℝ))*edgeMass ed x e := by
  classical
  let Q := gainRigidityUnused ed x
  let R := gainRigidityRankLoss ed x
  let y := edgeMass ed x
  have hrank (e : E) : 1≤(ed e).card := (hne e).card_pos
  have HS := weighted_overlap_charges ed x
    (fun e f => rankExcess (ed e).card (ed f).card/2)
    hx.1 hrank hcl (fun e f=>by
      have HR : rankExcess (ed f).card (ed e).card = rankExcess (ed e).card (ed f).card := by
        unfold rankExcess
        ring
      dsimp only
      rw [HR]
      linarith)
  have HU : (∑ e,∑ f,overlapTerm ed x e f)+Q=
      ∑ e,(1+starSurcharge ((ed e).card:ℝ))*y e := by
    unfold Q gainRigidityUnused
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    unfold overlapTerm
    rw [← Finset.mul_sum,gain_overlap_load_exact]
    simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [← mul_add,← star_card_surcharge (hrank e)]
    dsimp only [y]
    ring
  change Moments ed y+R≤_ at HS
  change Moments ed y+R+Q≤_
  linarith only [HS,HU]

theorem gain_rigidity_terms_nonneg (ed : E→Finset V) (x : E→ℝ)
    (hx : Feasible ed x) (hne : ∀ e,(ed e).Nonempty) :
    0≤gainRigidityRankLoss ed x ∧ 0≤gainRigidityUnused ed x := by
  have hr (e : E) : 1≤(ed e).card := (hne e).card_pos
  have hdisc (e : E) : 0≤discount (ed e).card := sampling_discount_nonneg (hr e)
  have hy (e : E) : 0≤edgeMass ed x e := mul_nonneg (hdisc e) (hx.1 e)
  constructor
  · unfold gainRigidityRankLoss
    exact Finset.sum_nonneg fun e _=>Finset.sum_nonneg fun f _=>
      mul_nonneg (mul_nonneg (div_nonneg (rankExcess_nonneg (hr e) (hr f)) (by norm_num)) (hy e)) (hy f)
  · unfold gainRigidityUnused
    exact Finset.sum_nonneg fun e _=>mul_nonneg (mul_nonneg (hdisc e) (hy e))
      (Finset.sum_nonneg fun v _=>sub_nonneg.mpr (hx.2 v))

#print axioms gain_rigidity_moment_unused
#print axioms gain_rigidity_terms_nonneg
end
end FKS
