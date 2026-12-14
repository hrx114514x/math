import Suite.MatroidV22RainbowAnchorDeficit
import Suite.MatroidV10SparsePressureAccounting

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B Ω : Type} [Fintype E] [Fintype C] [Fintype B] [Fintype Ω]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

theorem sparse_rainbow_ordinary_expensive_only_multiblocked
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (S : Finset E) (hS : commonRankIndependent r S)
    (x q : E→ℝ) (hx : ∀ e,0≤x e)
    (hOpt : ∀ T,commonRankIndependent r T → rankLoad q T≤rankLoad q S) :
    rankLoad (sparsePricePressure part (sparseActualOrdinary part loc) x (fun f a => q f<q a)) S≤
      2*sparseRainbowExtraBlockMass r S x := by
  classical
  let ord := sparseActualOrdinary part loc
  let U := (Finset.univ : Finset E)\S
  let W := S.product (Finset.univ : Finset C)
  let hit (i : E×C) (a : E) := a∈sparseOrdinaryFiber part ord i.2 i.1 ∧ q i.1<q a
  let deg (a : E) := (sparseBlockedColors r S a).card
  let cnt (a : E) := (W.filter (fun i => hit i a)).card
  have hOrd (c : C) (b : B) (h : ord (c,b)) (T : Finset E) (hT : ∀ a∈T,part c a=b) :
      loc (c,b) T≤1 := (hm (c,b) (show T⊆Finset.univ.filter (fun e => part c e=b) from
        fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT a ha⟩)).trans h
  have hContract (i : E×C) (hi : i∈W) (a : E) (hh : hit i a) : a∉S ∧ 2≤deg a := by
    have hf := (Finset.mem_product.mp hi).1
    have hP := (sparse_mem_ordinary_fiber part ord i.2 a i.1).mp hh.1
    have hA : a∉S := by
      intro ha
      have hRef := (sparse_mem_ordinary_fiber part ord i.2 a a).mpr ⟨hP.2.symm ▸ hP.1,rfl⟩
      have h := sparse_ordinary_rows_unique_per_color r hr part loc hR h0 ord hOrd S hS
        i.2 a i.1 ha hf a hRef hh.1
      exact (lt_irrefl _ (h ▸ hh.2))
    have ho : ∀ e∈({i.1,a}:Finset E),part i.2 e=part i.2 i.1 := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl|he
      · rfl
      · rw [Finset.mem_singleton.mp he,hP.2]
    have hR' := (direct_sum_same_part_rank (part i.2) (fun b => loc (i.2,b)) (r i.2)
      (hR i.2) (fun b => h0 (i.2,b)) _ _ ho).trans_le (hOrd _ _ hP.1 _ ho)
    obtain ⟨c,hc,hv⟩ := cheaper_parallel_pivot_forces_another_blocker r q
      (hr.mono) (hr.submod) (hr.cardLe) (hr.step) S i.1 a i.2 hf hA hS
      ⟨hr.singleton _ _,hr.singleton _ _,hR'⟩ hh.2 hOpt
    have he : r c (insert a S)=r c S := by
      have hM := hr.mono c (Finset.subset_insert a S)
      have h := hS c
      omega
    have h₂ : c∈sparseBlockedColors r S a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    have h₁ := sparse_ordinary_hit_is_blocked r hr part loc hR h0 ord hOrd S i.2 i.1 hf a hh.1
    have hSub : ({c,i.2}:Finset C)⊆sparseBlockedColors r S a :=
      Finset.insert_subset h₂ (Finset.singleton_subset_iff.mpr h₁)
    refine ⟨hA,?_⟩
    simpa [hc] using Finset.card_le_card hSub
  have hCnt (a : E) : cnt a≤deg a := by
    have hh := sparse_true_ordinary_multiplicity r hr part loc hR h0 ord
      hOrd S hS W (fun _ hi => (Finset.mem_product.mp hi).1) hit a (fun _ _ hh => hh.1)
    convert hh using 2 <;> (ext i; simp only [Finset.mem_filter])
  have hU (a : E) (ha : a∉U) : cnt a=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hi
    exact ha (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(hContract i hi a hh).1⟩)
  have hVan (a : E) (_ : a∈U) (hd : deg a=1) (hp : 0<cnt a) : a∈(∅ : Finset E) := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
    obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hi
    have h := (hContract i hi a hh).2
    omega
  have hI := sparse_client_multi_or_single_bound U deg cnt x hx ∅ hCnt hU hVan
  have hSum : rankLoad (sparsePricePressure part ord x (fun f a => q f<q a)) S=
      ∑ a : E,(cnt a:ℝ)*x a := by
    have hRew (i : E×C) :
        Finset.univ.filter (hit i)=(sparseOrdinaryFiber part ord i.2 i.1).filter (fun a => q i.1<q a) := by
      ext a
      simp [hit]
    have hh := sparse_real_client_incidence_sum W hit x
    calc
      _ = ∑ i∈W,rankLoad x (Finset.univ.filter (hit i)) := by
        simp only [hRew,W,rankLoad,sparsePricePressure]
        exact (Finset.sum_product S (Finset.univ : Finset C)
          (fun i => ∑ a∈(sparseOrdinaryFiber part ord i.2 i.1).filter (fun a => q i.1<q a),x a)).symm
      _ = _ := by
        refine (Eq.trans ?_ hh).trans (Finset.sum_congr rfl (fun a _ => ?_))
        · apply Finset.sum_congr rfl
          intro i _
          apply congrArg (rankLoad x)
          ext a
          simp only [Finset.mem_filter]
        · apply congrArg (fun n : ℕ => (n:ℝ)*x a)
          apply congrArg Finset.card
          ext i
          simp only [Finset.mem_filter]
  rw [hSum]
  simpa only [Finset.inter_empty,rankLoad,Finset.sum_empty,add_zero] using hI

theorem sparse_rainbow_price_pressure_swap
    (part : C→E→B) (ord : C×B→Prop) (x q : E→ℝ) :
    (∑ f : E,x f*sparsePricePressure part ord x (fun f a => q a<q f) f)=
      ∑ f : E,x f*sparsePricePressure part ord x (fun f a => q f<q a) f := by
  classical
  unfold sparsePricePressure rankLoad
  have hFilter (c : C) (f : E) (p : E→Prop) :
      (sparseOrdinaryFiber part ord c f).filter p=
        Finset.univ.filter (fun a => a∈sparseOrdinaryFiber part ord c f ∧ p a) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  simp_rw [hFilter,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset E)) (t := (Finset.univ : Finset C))]
  conv_rhs => rw [Finset.sum_comm (s := (Finset.univ : Finset E)) (t := (Finset.univ : Finset C))]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro f _
  have h : f∈sparseOrdinaryFiber part ord c a ↔ a∈sparseOrdinaryFiber part ord c f := by
    rw [sparse_mem_ordinary_fiber,sparse_mem_ordinary_fiber]
    exact ⟨fun ⟨ho,h⟩ => ⟨h.symm ▸ ho,h.symm⟩,fun ⟨ho,h⟩ => ⟨h.symm ▸ ho,h.symm⟩⟩
  by_cases hf : f∈sparseOrdinaryFiber part ord c a
  · simp [hf,h.mp hf,mul_comm]
  · have hn : a∉sparseOrdinaryFiber part ord c f := fun hh => hf (h.mpr hh)
    simp [hf,hn]

#print axioms sparse_rainbow_ordinary_expensive_only_multiblocked
#print axioms sparse_rainbow_price_pressure_swap
end
end MatroidBounds
