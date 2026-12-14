import Suite.MatroidV10SparseReciprocalIncidence

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E V C : Type} [DecidableEq E] [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]

/-- Verified local weighted §5 bound from actual original incidence loads.
    Unit-price members Q meet both Q and B; half-price members B need
    not meet one another. The averaging step uses the exact slot fibers. -/
theorem private_unit_half_group_incidence_bound
    (Q B : Finset E) (hDis : Disjoint Q B)
    (ed : E → Finset V) (color : V → C) (d : ℕ) (hd : 0<d)
    (x : E → ℝ) (hxQ : ∀ e∈Q,0<x e) (hxB : ∀ e∈B,0≤x e)
    (hMatch : ∀ e∈Q∪B, ∀ c, ∃! v,v∈ed e ∧ color v=c)
    (hK : ∀ e∈Q∪B,(ed e).card=d+1)
    (hInt : ∀ e∈Q, ∀ f∈Q∪B, ∃ v,v∈ed e ∧ v∈ed f)
    (hCap : ∀ v,rankLoad x ((Q∪B).filter (fun e => v∈ed e))≤1)
    (hY : 2<rankLoad x Q) :
    rankLoad x Q+(rankLoad x B)/2≤d := by
  classical
  let l (v : V) := rankLoad x (Q.filter (fun e => v∈ed e))
  let b (v : V) := rankLoad x (B.filter (fun e => v∈ed e))
  let Y := rankLoad x Q
  let Z := rankLoad x B
  have hx (e : E) (he : e∈Q∪B) : 0≤x e := by
    rcases Finset.mem_union.mp he with h|h
    · exact (hxQ e h).le
    · exact hxB e h
  have hL0 (v : V) : 0≤l v := Finset.sum_nonneg (fun e he => (hxQ e (Finset.mem_filter.mp he).1).le)
  have hL1 (v : V) : l v≤1 := by
    apply le_trans _ (hCap v)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e he _ => hx e (Finset.mem_filter.mp he).1)
    intro e he
    obtain ⟨heQ,hv⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ heQ,hv⟩
  have hLocal (v : V) (hv : 0<l v) : Y+Z≤(d:ℝ)+b v := by
    let A := Q.filter (fun e => v∈ed e)
    let F := (Q∪B).filter (fun e => v∉ed e)
    let ed' (e : E) := (ed e).filter (fun w => color w≠color v)
    have hCard (e : E) (he : e∈Q∪B) : (ed' e).card=d := by
      obtain ⟨w,hw,hUni⟩ := hMatch e he (color v)
      have hEq : ed' e=(ed e).erase w := by
        ext p
        simp only [ed',Finset.mem_filter,Finset.mem_erase]
        constructor
        · rintro ⟨hp,hpC⟩
          exact ⟨fun he => hpC (he ▸ hw.2),hp⟩
        · rintro ⟨hne,hp⟩
          exact ⟨hp,fun hC => hne (hUni p ⟨hp,hC⟩)⟩
      rw [hEq,Finset.card_erase_of_mem hw.1,hK e he,add_tsub_cancel_right]
    have hSum : l v+rankLoad x F=Y+Z-b v := by
      have hF : rankLoad x F+rankLoad x ((Q∪B).filter (fun e => v∈ed e))=Y+Z := by
        unfold rankLoad Y Z F
        rw [add_comm,Finset.sum_filter_add_sum_filter_not,Finset.sum_union hDis]
        rfl
      have hAB : rankLoad x ((Q∪B).filter (fun e => v∈ed e))=l v+b v := by
        unfold rankLoad l b
        have hD : Disjoint (Q.filter (fun e => v∈ed e)) (B.filter (fun e => v∈ed e)) :=
          Finset.disjoint_left.mpr (fun e he hf =>
            Finset.disjoint_left.mp hDis (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1)
        rw [Finset.filter_union,Finset.sum_union hD]
        rfl
      linarith only [hF,hAB]
    have hM : 0<rankLoad x F := by
      have hLeft : rankLoad x (Q.filter (fun e => v∉ed e))≤rankLoad x F := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e he _ => hx e (Finset.mem_filter.mp he).1)
        intro e he
        obtain ⟨heQ,hv⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ heQ,hv⟩
      have hF : l v+rankLoad x (Q.filter (fun e => v∉ed e))=Y :=
        Finset.sum_filter_add_sum_filter_not Q (fun e => v∈ed e) x
      linarith only [hY,hF,hLeft,hL1 v]
    have hCap' (w : V) :
        rankLoad x (A.filter (fun e => w∈ed' e))+rankLoad x (F.filter (fun e => w∈ed' e))≤1 := by
      have hD : Disjoint (A.filter (fun e => w∈ed' e)) (F.filter (fun e => w∈ed' e)) := by
        apply Finset.disjoint_left.mpr
        intro e he hf
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hS : (A.filter (fun e => w∈ed' e))∪(F.filter (fun e => w∈ed' e))⊆
          (Q∪B).filter (fun e => w∈ed e) := by
        intro e he
        rcases Finset.mem_union.mp he with h|h
        · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,
            (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).1⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,
            (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).1⟩
      unfold rankLoad
      rw [← Finset.sum_union hD]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun e he _ => hx e (Finset.mem_filter.mp he).1)).trans (hCap w)
    have hCross (e : E) (he : e∈A) (f : E) (hf : f∈F) : ¬Disjoint (ed' e) (ed' f) := by
      obtain ⟨heQ,hve⟩ := Finset.mem_filter.mp he
      obtain ⟨hfU,hvf⟩ := Finset.mem_filter.mp hf
      obtain ⟨w,hwe,hwf⟩ := hInt e heQ f hfU
      have hW : color w≠color v := by
        intro hc
        obtain ⟨a,ha,hUni⟩ := hMatch e (Finset.mem_union_left _ heQ) (color v)
        have hEq := (hUni w ⟨hwe,hc⟩).trans (hUni v ⟨hve,rfl⟩).symm
        exact hvf (hEq ▸ hwf)
      exact Finset.not_disjoint_iff.mpr ⟨w,Finset.mem_filter.mpr ⟨hwe,hW⟩,
        Finset.mem_filter.mpr ⟨hwf,hW⟩⟩
    have hRec := sparse_reciprocal_real_incidence A F ed' x d hd
      (fun e he => hxQ e (Finset.mem_filter.mp he).1)
      (fun e he => hx e (Finset.mem_filter.mp he).1)
      (fun e he => hCard e (Finset.mem_union_left _ (Finset.mem_filter.mp he).1))
      (fun e he => (hCard e (Finset.mem_filter.mp he).1).le) hCap' hv hM
    dsimp only at hRec
    have hMiss (e : E) (he : e∈A) :
        rankLoad x (F.filter (fun f => Disjoint (ed' e) (ed' f)))=0 := by
      apply Finset.sum_eq_zero
      intro f hf
      exact False.elim (hCross e he f (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2)
    have hh :
        (∑ e ∈ A,x e*rankLoad x (F.filter (fun f => Disjoint (ed' e) (ed' f))))=0 :=
      Finset.sum_eq_zero (fun e he => by rw [hMiss e he,mul_zero])
    rw [hh,zero_div,mul_zero,add_zero] at hRec
    change l v+rankLoad x F≤(d:ℝ) at hRec
    linarith only [hRec,hSum]
  have hSumL : (∑ v : V,l v)=((d:ℝ)+1)*Y := by
    simp only [l,rankLoad,Finset.sum_filter,Y]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [← Finset.sum_filter,Finset.filter_univ_mem,Finset.sum_const,nsmul_eq_mul,
      hK e (Finset.mem_union_left _ he),Nat.cast_add,Nat.cast_one]
  have hSumLB : (∑ v : V,l v*b v)≤((d:ℝ)+1)*Z := by
    change (∑ v : V,l v*b v)≤((d:ℝ)+1)*(∑ e ∈ B,x e)
    simp only [b,rankLoad,Finset.sum_filter,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro e he
    simp only [mul_ite,mul_zero]
    rw [← Finset.sum_filter,Finset.filter_univ_mem,← Finset.sum_mul]
    have hh : (∑ v ∈ ed e,l v)≤(d:ℝ)+1 := by
      simpa [hK e (Finset.mem_union_right _ he)] using
        (Finset.sum_le_sum (s := ed e) (fun v _ => hL1 v))
    exact mul_le_mul_of_nonneg_right hh (hxB e he)
  have hBound := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ =>
    show l v*(Y+Z-(d:ℝ))≤l v*b v by
      by_cases h : 0<l v
      · exact mul_le_mul_of_nonneg_left (by linarith only [hLocal v h]) h.le
      · have hh : l v=0 := le_antisymm (le_of_not_gt h) (hL0 v)
        simp [hh])
  rw [← Finset.sum_mul,hSumL] at hBound
  have hh : Y*(Y+Z-(d:ℝ))≤Z := by
    apply le_of_mul_le_mul_left _ (show 0<(d:ℝ)+1 by positivity)
    have h := hBound.trans hSumLB
    nlinarith only [h]
  have hNon : 0≤Z := Finset.sum_nonneg hxB
  have hMul := mul_nonneg (show 0≤Y-2 by linarith only [hY]) hNon
  have hScaled : Y*(Y+Z/2-(d:ℝ))≤0 := by nlinarith only [hh,hMul]
  have hPos : 0<Y := by linarith only [hY]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hScaled hPos)

#print axioms private_unit_half_group_incidence_bound
end
end MatroidBounds
