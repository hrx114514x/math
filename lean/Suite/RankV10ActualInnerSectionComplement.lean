import Suite.RankV10ActualFixedShiftCommonProjection

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 3600000

/-- The actual cross-coordinate identities build a genuine external
projection and prove complementarity with the common kernel, including
the empty external family. -/
theorem actual_group_kernel_and_external_are_complementary
    {B ι : Type*} [Fintype ι] [AddCommGroup B] [Module ℂ B]
    {W : ι→Type*} [∀ i,AddCommGroup (W i)] [∀ i,Module ℂ (W i)]
    (e : ∀ i,W i→ₗ[ℂ] B) (p : ∀ i,B→ₗ[ℂ] W i)
    (diag : ∀ i x,p i (e i x)=x)
    (off : ∀ i j,i≠j→∀ x,p i (e j x)=0) :
    IsCompl (⨅ i,LinearMap.ker (p i)) (Submodule.span ℂ (⋃ i,Set.range (e i))) := by
  classical
  let Q := ⨅ i,LinearMap.ker (p i)
  let X := Submodule.span ℂ (⋃ i,Set.range (e i))
  let L : B→ₗ[ℂ] B := ∑ i,(e i).comp (p i)
  have eval (b : B) : L b=∑ i,e i (p i b) := by simp [L,LinearMap.sum_apply]
  have left (b : B) : b-L b∈Q := by
    rw [Submodule.mem_iInf]
    intro j
    rw [LinearMap.mem_ker,eval,map_sub,map_sum,Finset.sum_eq_single j,diag,sub_self]
    · intro i _ hij
      exact off j i hij.symm _
    · simp
  have right (b : B) : L b∈X := by
    rw [eval]
    exact X.sum_mem (fun i _=>Submodule.subset_span (Set.mem_iUnion.mpr ⟨i,⟨_,rfl⟩⟩))
  have idX (b : B) (hb : b∈X) : L b=b := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · intro x hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨v,rfl⟩ := hi
      rw [eval,Finset.sum_eq_single i,diag]
      · intro j _ hji
        rw [off j i hji,map_zero]
      · simp
    · exact map_zero _
    · intro x y _ _ hx hy
      rw [map_add,hx,hy]
    · intro t x _ hx
      rw [map_smul,hx]
  refine ⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff_le_sup.mpr ?_⟩
  · intro b hq hx
    have hzero : L b=0 := by
      rw [eval]
      apply Finset.sum_eq_zero
      intro i _
      rw [LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hq i),map_zero]
    exact (idX b hx).symm.trans hzero
  · intro b _
    exact Submodule.mem_sup.mpr ⟨b-L b,left b,L b,right b,sub_add_cancel ..⟩

/-- Refine the actual common kernel into a retained section and the zero
fiber; its genuine global complement is the zero fiber plus all external
groups. This is genuine complementarity, not just a dimension count. -/
theorem actual_refined_kernel_section_complements_external_and_zero
    {B : Type*} [AddCommGroup B] [Module ℂ B]
    (T V Q X : Submodule ℂ B) (c : IsCompl Q X)
    (split : T⊔V=Q) (d : Disjoint T V) :
    IsCompl T (V⊔X) := by
  have tq : T≤Q := by rw [←split]; exact le_sup_left
  have vq : V≤Q := by rw [←split]; exact le_sup_right
  refine ⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩
  · intro b hb h
    obtain ⟨v,hv,x,hx,rfl⟩ := Submodule.mem_sup.mp h
    have he : x=(v+x)-v := by abel
    have xq : x∈Q := he.symm ▸ Q.sub_mem (tq hb) (vq hv)
    have x0 : x=0 := Submodule.disjoint_def.mp c.disjoint x xq hx
    subst x
    simp only [add_zero] at hb ⊢
    exact Submodule.disjoint_def.mp d v hb hv
  · rw [←sup_assoc,split]
    exact c.sup_eq_top

end PPTRank

#print axioms PPTRank.actual_group_kernel_and_external_are_complementary
#print axioms PPTRank.actual_refined_kernel_section_complements_external_and_zero

