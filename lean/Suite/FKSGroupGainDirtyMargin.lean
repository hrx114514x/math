import Suite.FKSGroupGainDirtyPivot
import Suite.FKSSamplingBoundaryMeasure

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1250000
attribute [local instance] Classical.propDecidable
variable {V E P : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] [DecidableEq P]
variable {ed : E→Finset V} {label : E→P}

theorem RetainedStarCatalogue.gainLiveResidual_unit_third
    (B : RetainedStarCatalogue ed label) (keep : E→Prop) (t : Finset E) (cover : E→E)
    (j : {c // c∈B.stars}) : B.gainLiveResidual keep t cover j≤1/3 := by
  unfold RetainedStarCatalogue.gainLiveResidual
  split
  · dsimp only
    split
    · unfold ActualStarPartition.localResidual
      split
      · unfold fourChoice
        split <;> norm_num
      · apply (min_le_right _ _).trans
        unfold clippedLeafResidual
        apply (div_le_iff₀ (by positivity)).mpr
        push_cast
        ring_nf
        norm_num
    · norm_num
  · norm_num

theorem gain_dirty_vertex_cost_caps
    (ed : E→Finset V) (R : E→Prop) (e : E) (r : ℝ)
    (h2 : 2≤(ed e).card) (hR : r≤1/3) :
    gainRobustOrdinary ed R e+r≤1 ∧
      (3≤(ed e).card → gainRobustOrdinary ed R e+r≤20/21) := by
  have H0 := gain_ordinary_robust_le_two_thirds ed R e h2
  refine ⟨by linarith only [H0,hR],?_⟩
  intro h3
  have H3 : (3:ℝ)≤(ed e).card := by exact_mod_cast h3
  have HC := star_surcharge_anti (by norm_num : (2:ℝ)≤3) H3
  norm_num [starSurcharge] at HC
  have H : gainRobustOrdinary ed R e≤1/3+(2/7:ℝ) := by
    unfold gainRobustOrdinary
    rw [linearSurcharge,star_card_surcharge ((by decide : 1≤2).trans h2)]
    split
    · norm_num
    · unfold starSurcharge; linarith only [HC]
  linarith only [H,hR]

/-- A disjoint ownership certificate for dirty leaves gives the
manuscript's average saving: one paid owner can cover itself and
at most four extra vertices. -/
theorem gain_dirty_grouped_margin (vert paid : Finset P) (owner : P→P) (penalty : P→ℝ)
    (links : ℕ)
    (hSub : paid⊆vert) (hOwn : ∀ v∈vert,owner v∈paid)
    (hCap : ∀ p∈paid,(vert.filter (fun v=>owner v=p)).card≤5)
    (hPenalty : ∀ v∈vert,penalty v≤1)
    (hPaid : ∀ p∈paid,penalty p≤1-1/21)
    (hConn : vert.card≤links+1) :
    let ν := 2*(links:ℝ)-(vert.card:ℝ)
    ν/20000-2≤ν-(∑ v∈vert,penalty v) := by
  classical
  dsimp only
  have HV : vert.card≤5*paid.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f:=owner) hOwn]
    calc
      _ ≤ ∑ p∈paid,(5:ℕ) := Finset.sum_le_sum hCap
      _ = _ := by simp [nsmul_eq_mul,Nat.mul_comm]
  have HV' : (vert.card:ℝ)≤5*paid.card := by exact_mod_cast HV
  have HC : (vert.card:ℝ)≤(links:ℝ)+1 := by exact_mod_cast hConn
  have HS : (∑ v∈vert,penalty v)≤(vert.card:ℝ)-(paid.card:ℝ)/21 := by
    calc
      _ ≤ ∑ v∈vert,((1:ℝ)-(if v∈paid then 1/21 else 0)) := Finset.sum_le_sum (fun v hv=>by
        by_cases H : v∈paid
        · simpa [H] using hPaid v H
        · simpa [H] using hPenalty v hv)
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.sum_filter]
        have HF : vert.filter (fun v=>v∈paid)=paid := by
          ext e
          exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨hSub h,h⟩⟩
        rw [HF]
        simp [nsmul_eq_mul,div_eq_mul_inv]
  have HN : (0:ℝ)≤vert.card := by positivity
  linarith only [HS,HV',HC,HN]

#print axioms RetainedStarCatalogue.gainLiveResidual_unit_third
#print axioms gain_dirty_vertex_cost_caps
#print axioms gain_dirty_grouped_margin
end
end FKS
