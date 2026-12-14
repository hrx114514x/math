import Suite.MatroidV22RainbowReciprocalSlot
import Suite.MatroidV10SparseReciprocal

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E V : Type} [DecidableEq E] [DecidableEq V]

/-- Actual finite lines in the rainbow stronger reciprocal estimate.
The complementary line omits the designated blocked color as well as the anchor. -/
theorem sparse_rainbow_reciprocal_incidence
    (A F : Finset E) (ed : E → Finset V) (x : E → ℝ)
    (d : ℕ) (hd : 1<d)
    (hxA : ∀ e∈A,0<x e) (hxF : ∀ e∈F,0≤x e)
    (hA : ∀ e∈A,(ed e).card=d) (hF : ∀ e∈F,((ed e).card:ℝ)≤(d:ℝ)-1)
    (hCap : ∀ v,rankLoad x (A.filter (fun e => v∈ed e))+
      rankLoad x (F.filter (fun e => v∈ed e))≤1)
    (hMeet : ∀ a∈A,∀ b∈F,¬Disjoint (ed a) (ed b))
    (hL : 0<rankLoad x A) (hM : 0<rankLoad x F) :
    rankLoad x A+rankLoad x F≤(d:ℝ)-rankLoad x A/((d:ℝ)-1) := by
  classical
  let C := A.biUnion ed
  let a (v : V) := rankLoad x (A.filter (fun e => v∈ed e))
  let f (v : V) := rankLoad x (F.filter (fun e => v∈ed e))
  let l := rankLoad x A
  let M := rankLoad x F
  let miss (e : E) := rankLoad x (F.filter (fun f => Disjoint (ed e) (ed f)))
  let missed := (∑ e ∈ A,x e*miss e)/l
  have hPosA (v : V) (hv : v∈C) : 0<a v := by
    obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
    have hle := Finset.single_le_sum (s := A.filter (fun e => v∈ed e)) (f := x)
      (fun e he => (hxA e (Finset.mem_filter.mp he).1).le)
      (Finset.mem_filter.mpr ⟨he,hve⟩)
    exact (hxA e he).trans_le hle
  have hNonF (v : V) : 0≤f v := Finset.sum_nonneg (fun e he => hxF e (Finset.mem_filter.mp he).1)
  have hSwap (g : V → ℝ) :
      (∑ v ∈ C,a v*g v)=∑ e ∈ A,x e*(∑ v ∈ ed e,g v) := by
    simp only [a,rankLoad,Finset.sum_filter,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.mul_sum]
    have hS : C.filter (fun v => v∈ed e)=ed e := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2,fun hv => ⟨Finset.mem_biUnion.mpr ⟨e,he,hv⟩,hv⟩⟩
    conv_rhs => rw [← hS,Finset.sum_filter]
    simp only [ite_mul,zero_mul]
  have hTA : (∑ v ∈ C,a v)=(d:ℝ)*l := by
    have hh := hSwap (fun _ => 1)
    simp only [mul_one,Finset.sum_const,nsmul_eq_mul,hA] at hh
    rw [hh]
    unfold l rankLoad
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e he => by rw [hA e he,mul_comm])
  have hTF : (∑ v ∈ C,f v)≤((d:ℝ)-1)*M := by
    unfold f M rankLoad
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hS : C.filter (fun v => v∈ed e)⊆ed e := fun _ h => (Finset.mem_filter.mp h).2
    have hm : ((C.filter (fun v => v∈ed e)).card:ℝ)≤(ed e).card := by
      exact_mod_cast Finset.card_le_card hS
    exact mul_le_mul_of_nonneg_right (hm.trans (hF e he)) (hxF e he)
  have hCover (e : E) (he : e∈A) : M-miss e≤∑ v ∈ ed e,f v := by
    have hCut : M-miss e=rankLoad x (F.filter (fun g => ¬Disjoint (ed e) (ed g))) := by
      unfold M miss rankLoad
      have hh := Finset.sum_filter_add_sum_filter_not
        (s := F) (p := fun g => Disjoint (ed e) (ed g)) (f := x)
      linarith only [hh]
    rw [hCut]
    simp only [f,rankLoad,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro g hg
    by_cases h : ¬Disjoint (ed e) (ed g)
    · obtain ⟨v,hv,hvg⟩ := Finset.not_disjoint_iff.mp h
      have hh := Finset.single_le_sum (s := ed e)
        (f := fun v => if v∈ed g then x g else 0)
        (fun w _ => by by_cases hw : w∈ed g <;> simp [hw,hxF g hg]) hv
      simpa [h,hvg] using hh
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun v _ => by by_cases hv : v∈ed g <;> simp [hv,hxF g hg])
  have hTS : (∑ v ∈ C,a v*(1-f v))≤l*((d:ℝ)-M+missed) := by
    rw [hSwap]
    have hU (e : E) (he : e∈A) : (∑ v ∈ ed e,(1-f v))≤(d:ℝ)-M+miss e := by
      simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,hA e he]
      linarith only [hCover e he]
    have h := Finset.sum_le_sum (s := A) (fun e he => mul_le_mul_of_nonneg_left (hU e he) (hxA e he).le)
    have hEq : (∑ e ∈ A,x e*((d:ℝ)-M+miss e)) = l*((d:ℝ)-M+missed) := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
      unfold missed
      have hcancel : l*((∑ e ∈ A,x e*miss e)/l)=∑ e ∈ A,x e*miss e := by
        exact mul_div_cancel₀ _ hL.ne'
      change l*((d:ℝ)-M)+(∑ e ∈ A,x e*miss e) = _
      rw [hcancel]
    rwa [hEq] at h
  have hMiss : missed=0 := by
    unfold missed
    have hZero (a : E) (ha : a∈A) : miss a=0 := by
      have hE : F.filter (fun f => Disjoint (ed a) (ed f))=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro b hb
        exact hMeet a ha b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
      simp [miss,hE,rankLoad]
    rw [Finset.sum_eq_zero (fun a ha => by rw [hZero a ha,mul_zero]),zero_div]
  rw [hMiss,add_zero] at hTS
  have hdR : (1:ℝ)<d := by exact_mod_cast hd
  exact sparse_rainbow_reciprocal_slot_bound C a f (d:ℝ) l M hdR hL hM hPosA
    (fun v _ => hNonF v) (fun v _ => hCap v) hTA hTF hTS

#print axioms sparse_rainbow_reciprocal_incidence
end
end MatroidBounds
