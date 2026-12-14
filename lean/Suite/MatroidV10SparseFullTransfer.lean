import Suite.MatroidV10SparseReciprocalIncidence
import Suite.MatroidV10SparseTransferOmission

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E V C : Type} [DecidableEq E] [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]

/-- The full exact_sparse §6 local transfer estimate (8), with actual
    Q/B/T label incidence families, reciprocal loads, and omitted colors. -/
theorem sparse_transfer_group_bound
    (Q B T : Finset E) (hQB : Disjoint Q B) (hT : Disjoint (Q∪B) T)
    (ed : E → Finset V) (color : V → C) (d : ℕ) (hd : 10^10≤d+1)
    (x : E → ℝ) (hxQ : ∀ e∈Q,0<x e) (hx : ∀ e,0≤x e)
    (hMatch : ∀ e∈Q∪B, ∀ c, ∃! v,v∈ed e ∧ color v=c)
    (hK : ∀ e∈Q∪B,(ed e).card=d+1)
    (hKT : ∀ e∈T,(ed e).card≤d)
    (hInt : ∀ e∈Q, ∀ f∈Q∪B, ∃ v,v∈ed e ∧ v∈ed f)
    (hContacts : ∀ t∈T, ((d:ℝ)+1)/5≤rankLoad x (Q.filter (fun e => ¬Disjoint (ed e) (ed t))))
    (hCap : ∀ v,rankLoad x (((Q∪B)∪T).filter (fun e => v∈ed e))≤1)
    (hY : (992/1000:ℝ)*((d:ℝ)+1)≤rankLoad x Q)
    (hYUp : rankLoad x Q≤d) :
    let Y := rankLoad x Q
    let Z := rankLoad x B
    let U := rankLoad x T
    Y+Z≤(d:ℝ)-(9/100)*U-(5/1000)*((d:ℝ)-Y)+(5/1000+2/((d:ℝ)+1))*Z := by
  classical
  dsimp only
  let l (v : V) := rankLoad x (Q.filter (fun e => v∈ed e))
  let b (v : V) := rankLoad x (B.filter (fun e => v∈ed e))
  let Y := rankLoad x Q
  let Z := rankLoad x B
  let U := rankLoad x T
  let k := (d:ℝ)+1
  have hk : (10:ℝ)^10≤k := by
    change (10:ℝ)^10≤(d:ℝ)+1
    exact_mod_cast hd
  have hd0 : 0<d := by omega
  have hk0 : 0<k := by positivity
  have hLB : (992/1000:ℝ)*k≤Y := hY
  have hSmallK : (10:ℝ)≤k := (by norm_num : (10:ℝ)≤10^10).trans hk
  have hYL : 9≤Y := by
    exact (by norm_num : (9:ℝ)≤(992/1000)*10).trans
      ((mul_le_mul_of_nonneg_left hSmallK (by norm_num)).trans hLB)
  have hY0 : 0<Y := by linarith
  have hxB (e : E) (_ : e∈B) : 0≤x e := hx e
  have hL0 (v : V) : 0≤l v := Finset.sum_nonneg (fun e he => (hxQ e (Finset.mem_filter.mp he).1).le)
  have hL1 (v : V) : l v≤1 := by
    apply le_trans _ (hCap v)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hx e)
    intro e he
    obtain ⟨heQ,hv⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ heQ),hv⟩
  let cut (v : V) (e : E) := (ed e).filter (fun w => color w≠color v)
  let miss (v : V) (e : E) := rankLoad x (T.filter (fun t => Disjoint (cut v e) (cut v t)))
  have hLocal (v : V) (hv : 0<l v) :
      l v*(Y+Z+U-(d:ℝ))≤l v*b v+(1+1/(Y-1))*
        (∑ e ∈ Q.filter (fun e => v∈ed e),x e*miss v e) := by
    let A := Q.filter (fun e => v∈ed e)
    let F₀ := (Q∪B).filter (fun e => v∉ed e)
    let F := F₀ ∪ T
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
    have hF₀T : Disjoint F₀ T := hT.mono_left (Finset.filter_subset _ _)
    have hSplit : rankLoad x F=rankLoad x F₀+U := Finset.sum_union hF₀T
    have hSum : l v+rankLoad x F=Y+Z+U-b v := by
      have hF : rankLoad x F₀+rankLoad x ((Q∪B).filter (fun e => v∈ed e))=Y+Z := by
        unfold rankLoad F₀
        rw [add_comm,Finset.sum_filter_add_sum_filter_not,Finset.sum_union hQB]
        rfl
      have hAB : rankLoad x ((Q∪B).filter (fun e => v∈ed e))=l v+b v := by
        unfold rankLoad l b
        have hD : Disjoint (Q.filter (fun e => v∈ed e)) (B.filter (fun e => v∈ed e)) :=
          Finset.disjoint_left.mpr (fun e he hf =>
            Finset.disjoint_left.mp hQB (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1)
        rw [Finset.filter_union,Finset.sum_union hD]
        rfl
      linarith only [hF,hAB,hSplit]
    have hM : Y-1≤rankLoad x F := by
      have hLeft : rankLoad x (Q.filter (fun e => v∉ed e))≤rankLoad x F := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hx e)
        intro e he
        obtain ⟨heQ,hv⟩ := Finset.mem_filter.mp he
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ heQ,hv⟩)
      have hF : l v+rankLoad x (Q.filter (fun e => v∉ed e))=Y :=
        Finset.sum_filter_add_sum_filter_not Q (fun e => v∈ed e) x
      linarith only [hF,hLeft,hL1 v]
    have hM0 : 0<rankLoad x F := by linarith only [hM,hYL]
    have hV0 : 0<Y-1 := by linarith only [hYL]
    have hCardT (e : E) (he : e∈T) : (ed' e).card≤d :=
      -- Transferables have one deleted slot before omission, hence at
      -- most d slots in the full representation (enforced below).
      (Finset.card_filter_le _ _).trans (hKT e he)
    have hCap' (w : V) :
        rankLoad x (A.filter (fun e => w∈ed' e))+rankLoad x (F.filter (fun e => w∈ed' e))≤1 := by
      have hD : Disjoint (A.filter (fun e => w∈ed' e)) (F.filter (fun e => w∈ed' e)) := by
        apply Finset.disjoint_left.mpr
        intro e he hf
        obtain ⟨heQ,hve⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hf).1 with hf|hf
        · exact (Finset.mem_filter.mp hf).2 hve
        · exact Finset.disjoint_left.mp hT (Finset.mem_union_left _ heQ) hf
      have hS : (A.filter (fun e => w∈ed' e))∪(F.filter (fun e => w∈ed' e))⊆
          ((Q∪B)∪T).filter (fun e => w∈ed e) := by
        intro e he
        rcases Finset.mem_union.mp he with h|h
        · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1),
            (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).1⟩
        · refine Finset.mem_filter.mpr ⟨?_,(Finset.mem_filter.mp (Finset.mem_filter.mp h).2).1⟩
          rcases Finset.mem_union.mp (Finset.mem_filter.mp h).1 with hf|hf
          · exact Finset.mem_union_left _ (Finset.mem_filter.mp hf).1
          · exact Finset.mem_union_right _ hf
      unfold rankLoad
      rw [← Finset.sum_union hD]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun e _ _ => hx e)).trans (hCap w)
    have hCross (e : E) (he : e∈A) (f : E) (hf : f∈F₀) : ¬Disjoint (ed' e) (ed' f) := by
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
    have hFc (e : E) (he : e∈F) : (ed' e).card≤d := by
      rcases Finset.mem_union.mp he with h|h
      · exact (hCard e (Finset.mem_filter.mp h).1).le
      · exact hCardT e h
    have hRec := sparse_reciprocal_real_incidence A F ed' x d hd0
      (fun e he => hxQ e (Finset.mem_filter.mp he).1) (fun e _ => hx e)
      (fun e he => hCard e (Finset.mem_union_left _ (Finset.mem_filter.mp he).1))
      hFc hCap' hv hM0
    dsimp only at hRec
    have hMiss (e : E) (he : e∈A) :
        rankLoad x (F.filter (fun f => Disjoint (ed' e) (ed' f)))=miss v e := by
      have hSet : F.filter (fun f => Disjoint (ed' e) (ed' f)) =
          T.filter (fun f => Disjoint (ed' e) (ed' f)) := by
        ext f
        constructor
        · intro hf
          obtain ⟨hfF,hd⟩ := Finset.mem_filter.mp hf
          rcases Finset.mem_union.mp hfF with h|h
          · exact False.elim (hCross e he f h hd)
          · exact Finset.mem_filter.mpr ⟨h,hd⟩
        · intro hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mp hf).1,
            (Finset.mem_filter.mp hf).2⟩
      rw [hSet]
    rw [Finset.sum_congr rfl (fun e he => congrArg (fun a => x e*a) (hMiss e he))] at hRec
    change l v+rankLoad x F≤(d:ℝ)+(1+l v/rankLoad x F)*((∑ e ∈ A,x e*miss v e)/l v) at hRec
    have hRec' := mul_le_mul_of_nonneg_left hRec hv.le
    have hRewrite : l v*((d:ℝ)+(1+l v/rankLoad x F)*((∑ e ∈ A,x e*miss v e)/l v)) =
        l v*(d:ℝ)+(1+l v/rankLoad x F)*(∑ e ∈ A,x e*miss v e) := by field_simp [hv.ne']; ring
    rw [hRewrite,hSum] at hRec'
    have hRatio : l v/rankLoad x F≤1/(Y-1) :=
      (div_le_div_of_nonneg_right (hL1 v) hM0.le).trans (one_div_le_one_div_of_le hV0 hM)
    have hMiss0 : 0≤∑ e ∈ A,x e*miss v e :=
      Finset.sum_nonneg (fun e _ => mul_nonneg (hx e) (Finset.sum_nonneg (fun t _ => hx t)))
    have hGrow := mul_le_mul_of_nonneg_right (add_le_add_left hRatio 1) hMiss0
    nlinarith only [hRec',hGrow]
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
  have hMissSum : (∑ v : V,∑ e ∈ Q.filter (fun e => v∈ed e),x e*miss v e)≤
      (4/5:ℝ)*k*Y*U := by
    have hh := sparse_transfer_uniform_omission_bound Q T ed color (d+1) (by omega)
      (fun e he => hK e (Finset.mem_union_left _ he)) (by
        intro e he v hv w hw heq
        obtain ⟨u,hu,hUni⟩ := hMatch e (Finset.mem_union_left _ he) (color w)
        exact (hUni v ⟨hv,heq⟩).trans (hUni w ⟨hw,rfl⟩).symm)
      x (fun e _ => hx e) (fun e _ => hx e) (k/5) hContacts
    dsimp only at hh
    have hSwap : (∑ v : V,∑ e ∈ Q.filter (fun e => v∈ed e),x e*miss v e) =
        ∑ e ∈ Q,x e*(∑ v ∈ ed e,miss v e) := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum]
      rw [← Finset.sum_filter,Finset.filter_univ_mem]
    rw [hSwap]
    have hTerm : (∑ e ∈ Q,x e*∑ v ∈ ed e,miss v e)≤(k*Y-(k-1)*(k/5))*U := by
      simpa only [Nat.cast_add,Nat.cast_one,k,Y,U,miss,cut] using hh
    have hYd : Y≤k-1 := by dsimp [k]; linarith only [hYUp]
    have hCoef : k*Y-(k-1)*(k/5)≤(4/5:ℝ)*k*Y := by
      have hCalc := mul_le_mul_of_nonneg_right hYd (show 0≤k/5 by positivity)
      linarith only [hCalc]
    exact hTerm.trans (mul_le_mul_of_nonneg_right hCoef (Finset.sum_nonneg (fun e _ => hx e)))
  have hPrice : Y+Z≤(d:ℝ)-(1/10)*U+(2/k)*Z := by
    have hPos : 0<Y-1 := by linarith only [hYL]
    have hOne : 0≤1+1/(Y-1) := by positivity
    have hTotal := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ =>
      show l v*(Y+Z+U-(d:ℝ))≤l v*b v+(1+1/(Y-1))*(∑ e ∈ Q.filter (fun e => v∈ed e),x e*miss v e) by
        by_cases h : 0<l v
        · exact hLocal v h
        · have h0 : l v=0 := le_antisymm (le_of_not_gt h) (hL0 v)
          rw [h0,zero_mul,zero_mul,zero_add]
          exact mul_nonneg hOne (Finset.sum_nonneg (fun e _ =>
            mul_nonneg (hx e) (Finset.sum_nonneg (fun t _ => hx t)))))
    rw [← Finset.sum_mul,hSumL,Finset.sum_add_distrib,← Finset.mul_sum] at hTotal
    have hMul := mul_le_mul_of_nonneg_left hMissSum hOne
    have h1 : (1+1/(Y-1))*(4/5:ℝ)≤9/10 := by
      have hq : 1/(Y-1)≤1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hYL])
      linarith only [hq]
    have hU0 : 0≤U := Finset.sum_nonneg (fun e _ => hx e)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0≤k*Y*U by positivity)
    have hZ0 : 0≤Z := Finset.sum_nonneg (fun e _ => hx e)
    have hYk : k≤2*Y := by
      have hh : (1/2:ℝ)*k≤Y := (mul_le_mul_of_nonneg_right (by norm_num) hk0.le).trans hLB
      calc
        _ = 2*((1/2:ℝ)*k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right hYk hZ0
    apply le_of_mul_le_mul_left _ (show 0<k*Y by positivity)
    have hRewrite : k*Y*((d:ℝ)-(1/10)*U+(2/k)*Z) =
        k*Y*((d:ℝ)-(1/10)*U)+2*Y*Z := by field_simp [hk0.ne']; ring
    rw [hRewrite]
    change k*Y*(Y+Z+U-(d:ℝ))≤_ at hTotal
    change _≤k*Z at hSumLB
    nlinarith only [hTotal,hSumLB,hMul,h2,h3]
  have hΔ : 0≤(d:ℝ)-Y := sub_nonneg.mpr hYUp
  have hT0 : 0≤U := Finset.sum_nonneg (fun e _ => hx e)
  have hB0 : 0≤Z := Finset.sum_nonneg (fun e _ => hx e)
  have hh := mul_le_mul_of_nonneg_left hPrice (show 0≤(995/1000:ℝ) by norm_num)
  have hPos := mul_nonneg (show 0≤(2/k)*(5/1000) by positivity) hB0
  nlinarith only [hh,hT0,hPos]

#print axioms sparse_transfer_group_bound
end
end MatroidBounds
