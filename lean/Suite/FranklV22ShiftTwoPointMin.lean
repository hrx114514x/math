import Suite.FranklV22ShiftEntropyClosed
import Suite.FranklV22ShiftExtremeMin
import Suite.FranklV22ShiftExtremeSupport

namespace FranklV22ShiftTwoPointMin
open Set Finset FranklV22ShiftExtremeSupport FranklV22ShiftExtremeMin
open FranklV22ShiftKernel FranklV22ShiftEntropyConcave FranklV22ShiftMomentConcavity
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem compact_meanSimplex (x : J→ℝ) (m : ℝ) : IsCompact (meanSimplex x m) := by
  apply (isCompact_Icc (a := (0 : J→ℝ)) (b := fun _ => (1:ℝ))).of_isClosed_subset
  · have h1 : IsClosed {p : J→ℝ | (0 : J→ℝ)≤p} := isClosed_Ici
    have hs : Continuous (fun p : J→ℝ => ∑ i,p i) := by fun_prop
    have hm : Continuous (fun p : J→ℝ => ∑ i,p i*x i) := by fun_prop
    exact h1.inter ((isClosed_singleton.preimage hs).inter (isClosed_singleton.preimage hm))
  · intro p hp
    refine ⟨hp.1,fun i => ?_⟩
    change p i≤1
    rw [←hp.2.1]
    exact single_le_sum (fun j _ => hp.1 j) (mem_univ i)

theorem convex_meanSimplex (x : J→ℝ) (m : ℝ) : Convex ℝ (meanSimplex x m) := by
  intro p hp q hq a b ha hb hab
  change (∀ i,0≤a*p i+b*q i) ∧ (∑ i,(a*p i+b*q i))=1 ∧
      (∑ i,((a*p i+b*q i)*x i))=m
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)),?_,?_⟩
  · simp only [sum_add_distrib,←mul_sum,hp.2.1,hq.2.1,mul_one,hab]
  · simp only [add_mul,mul_assoc,sum_add_distrib,←mul_sum,hp.2.2,hq.2.2]
    rw [←add_mul,hab,one_mul]

/-- SHIFT §3, actual two-point minimizer for the entropy-minus-linear
independent-pair functional, with an arbitrary comparison minorant. -/
theorem exists_two_point_min (x L p : J→ℝ) (k m : ℝ)
    (hx : ∀ i, 0≤x i ∧ x i≤1) (hp : p∈meanSimplex x m) :
    let f := fun z => h z-k*z
    ∃ q∈meanSimplex x m, ((univ.filter (fun i => 0<q i)).card≤2) ∧
      ∀ r∈meanSimplex x m, functional f x L q≤functional f x L r := by
  let f := fun z => h z-k*z
  change ∃ q∈meanSimplex x m, _ ∧ _
  have hcont : Continuous (functional f x L) := by unfold functional; fun_prop
  have hconc : ConcaveOn ℝ (meanSimplex x m) (functional f x L) := by
    refine ⟨convex_meanSimplex x m,?_⟩
    intro r hr q hq a b ha hb hab
    change a*functional f x L r+b*functional f x L q≤functional f x L (blend a b r q)
    exact FranklV22ShiftEntropyClosed.entropy_kernel_concave x L r q k m hx hr.2.2 hq.2.2 ha hb hab
  obtain ⟨q,hq,hmin⟩ := exists_extreme_min (compact_meanSimplex x m) ⟨p,hp⟩ hcont hconc
  refine ⟨q,extremePoints_subset hq,?_,hmin⟩
  by_contra hn
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp (lt_of_not_ge hn)
  exact extreme_no_three x q m hq hij hik hjk (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hk).2

end FranklV22ShiftTwoPointMin
#print axioms FranklV22ShiftTwoPointMin.exists_two_point_min
