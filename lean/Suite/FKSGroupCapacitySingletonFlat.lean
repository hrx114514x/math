import Suite.FKSGroupCapacityOptimalFace

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacity_supported_singleton_price_flat
    (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hx : CapacityFeasible ed b x)
    (hs : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*x e))
    (v : V) (e f : E) (he : ed e={v}) (hf : ed f={v})
    (hxe : 0<x e ∧ x e<1) (hxf : 0<x f ∧ x f<1) :
    w e=w f := by
  classical
  have Hle (i j : E) (Hi : ed i={v}) (Hj : ed j={v})
      (hxi : 0<x i ∧ x i<1) (hxj : 0<x j ∧ x j<1) : w i≤w j := by
    by_cases HI : i=j
    · simp [HI]
    let δ := min (1-x i) (x j)
    have hd : 0<δ := lt_min (sub_pos.mpr hxi.2) hxj.1
    have hd₁ : δ≤1-x i := min_le_left _ _
    have hd₂ : δ≤x j := min_le_right _ _
    let d (e : E) := δ*(singletonBasis i e-singletonBasis j e)
    let z (e : E) := x e+d e
    have hi : d i=δ := by simp [d,singletonBasis,HI]
    have hj : d j= -δ := by simp [d,singletonBasis,Ne.symm HI]
    have hF : CapacityFeasible ed b z := by
      refine ⟨fun e => ?_,fun v' => ?_⟩
      · by_cases H : e=i
        · subst e
          change 0≤x i+d i ∧ x i+d i≤1
          rw [hi]
          exact ⟨by linarith only [hxi.1,hd],by linarith only [hd₁]⟩
        · by_cases Hj' : e=j
          · subst e
            change 0≤x j+d j ∧ x j+d j≤1
            rw [hj]
            exact ⟨by linarith only [hd₂],by linarith only [hxj.2,hd]⟩
          · simpa [z,d,singletonBasis,H,Hj'] using hx.1 e
      · have H : (∑ e∈incidentEdges ed v',d e)=0 := by
          simp [d,← Finset.mul_sum,Finset.sum_sub_distrib,capacity_local_basis_sum,Hi,Hj]
        change (∑ e∈incidentEdges ed v',(x e+d e))≤_
        rw [Finset.sum_add_distrib,H,add_zero]
        exact hx.2 v'
    let M := ∑ e,w e*(discount (ed e).card*x e)
    have Hbound := adjustedCapacityPrice_bound ed b w M hne hs z hF
    rw [adjustedCapacityPrice_eval] at Hbound
    let q (e : E) := w e*discount (ed e).card
    have HH : (∑ e,w e*(discount (ed e).card*z e))=M+δ*(w i-w j) := by
      change (∑ e,w e*(discount (ed e).card*(x e+d e)))=_
      simp only [mul_add,Finset.sum_add_distrib,M]
      congr 1
      simp_rw [← mul_assoc]
      change (∑ e,q e*d e)=_
      have Hdelta (e : E) : q e*d e=δ*((if e=i then q e else 0)-(if e=j then q e else 0)) := by
        rw [show d e=δ*(singletonBasis i e-singletonBasis j e) by rfl]
        simp only [singletonBasis]
        by_cases HX : e=i <;> by_cases HY : e=j <;> simp [HX,HY,HI,Ne.symm HI] <;> ring
      simp_rw [Hdelta,← Finset.mul_sum,Finset.sum_sub_distrib]
      simp [q,Hi,Hj,discount,rankFactor]
    rw [HH] at Hbound
    have Hmul : δ*(w i-w j)≤0 := by linarith only [Hbound]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right Hmul hd)
  exact le_antisymm (Hle e f he hf hxe hxf) (Hle f e hf he hxf hxe)

#print axioms capacity_supported_singleton_price_flat
end
end FKS
