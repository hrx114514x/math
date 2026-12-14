import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1750000

/-- A repeated coordinate in the unrestricted k-fold product is bounded
by the largest atom times the (k-1)-fold total weight. -/
theorem pratt_label_sampling_collision_pair {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (w : α→ℝ) (M : ℝ) (h0 : ∀ a,0≤w a) (hM : ∀ a,w a≤M) (hM₀ : 0≤M)
    (i j : Fin k) (hij : i≠j) :
    (∑ f∈(Finset.univ : Finset (Fin k→α)).filter (fun f=>f i=f j),∏ l,w (f l))≤
       M*(∑ a,w a)^(k-1) := by
  let S := (Finset.univ : Finset (Fin k→α)).filter (fun f=>f i=f j)
  let T := (Finset.univ : Finset (Fin k)).erase i
  let F (f : Fin k→α) (l : {l // l∈T}) := f l.val
  have hJ : j∈T := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have hI : Set.InjOn F ↑S := by
    intro a ha b hb hab
    funext l
    by_cases he : l=i
    · subst l
      rw [(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2]
      exact congrFun hab ⟨j,hJ⟩
    · exact congrFun hab ⟨l,Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩⟩
  have ht : Fintype.card {l // l∈T}=k-1 := by
    rw [Fintype.card_coe,show T.card=((Finset.univ : Finset (Fin k)).card)-1 from
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  calc
    _ = ∑ f∈S,w (f i)*(∏ l∈T,w (f l)) := by
      apply Finset.sum_congr rfl
      intro f hf
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    _ ≤ M*(∑ f∈S,∏ l∈T,w (f l)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun f _=>mul_le_mul_of_nonneg_right (hM _) (Finset.prod_nonneg (fun _ _=>h0 _)))
    _ = M*(∑ g∈S.image F,∏ l,w (g l)) := by
      rw [Finset.sum_image (fun a ha b hb he=>hI ha hb he)]
      congr 1
      apply Finset.sum_congr rfl
      intro f hf
      symm
      exact Finset.prod_attach T (fun l=>w (f l))
    _ ≤ M*(∑ g : {l // l∈T}→α,∏ l,w (g l)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun g _ _=>Finset.prod_nonneg (fun _ _=>h0 _))) hM₀
    _ = _ := by
      rw [←Fintype.prod_sum (f:=fun _ : {l // l∈T}=>w),Finset.prod_const,Finset.card_univ,ht]

/-- A uniform O_k(max atom) error in removing all repeated coordinates. -/
theorem pratt_label_sampling_collision_mass {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (w : α→ℝ) (M : ℝ) (h0 : ∀ a,0≤w a) (hM : ∀ a,w a≤M) (hM₀ : 0≤M) :
    (∑ f∈(Finset.univ : Finset (Fin k→α)).filter (fun f=>¬Function.Injective f),∏ l,w (f l))≤
       (k:ℝ)^2*M*(∑ a,w a)^(k-1) := by
  let F := (Finset.univ : Finset (Fin k→α))
  let I := (Finset.univ : Finset (Fin k×Fin k)).filter (fun z=>z.1≠z.2)
  let C (z : Fin k×Fin k) := F.filter (fun f=>f z.1=f z.2)
  let t (f : Fin k→α) := ∏ l,w (f l)
  have ht (f) : 0≤t f := Finset.prod_nonneg (fun _ _=>h0 _)
  have hi : F.filter (fun f=>¬Function.Injective f)⊆I.biUnion C := by
    intro f hf
    have h := (Finset.mem_filter.mp hf).2
    have h' : ¬∀ i j : Fin k, f i = f j → i = j := h
    push_neg at h'
    obtain ⟨i,j,he,hij⟩:=h'
    exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  have hI : (I.card:ℝ)≤(k:ℝ)^2 := by
    have H := Finset.card_le_card (Finset.filter_subset (fun z : Fin k×Fin k=>z.1≠z.2) Finset.univ)
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,←pow_two] at H
    exact_mod_cast H
  have hUnion (U : Finset (Fin k×Fin k)) :
      (∑ f∈U.biUnion C,t f)≤∑ z∈U,∑ f∈C z,t f := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert z U hz ih =>
      rw [Finset.biUnion_insert,Finset.sum_insert hz]
      have H : (∑ f∈C z∪U.biUnion C,t f)+(∑ f∈C z∩U.biUnion C,t f)=
          (∑ f∈C z,t f)+(∑ f∈U.biUnion C,t f) := Finset.sum_union_inter
      have H0 : 0≤∑ f∈(C z∩U.biUnion C),t f := Finset.sum_nonneg (fun f _=>ht f)
      exact (show (∑ f∈C z∪U.biUnion C,t f)≤(∑ f∈C z,t f)+(∑ f∈U.biUnion C,t f) by
        linarith only [H,H0]).trans (add_le_add_left ih _)
  calc
    _ ≤ ∑ f∈I.biUnion C,t f := Finset.sum_le_sum_of_subset_of_nonneg hi (fun f _ _=>ht f)
    _ ≤ ∑ z∈I,∑ f∈C z,t f := hUnion I
    _ ≤ ∑ _z∈I,M*(∑ a,w a)^(k-1) :=
      Finset.sum_le_sum (fun z hz=>pratt_label_sampling_collision_pair k w M h0 hM hM₀ _
        _ (Finset.mem_filter.mp hz).2)
    _ = (I.card:ℝ)*(M*(∑ a,w a)^(k-1)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hI (by
      exact mul_nonneg hM₀ (pow_nonneg (Finset.sum_nonneg (fun _ _=>h0 _)) _))).trans_eq (by ring)

#print axioms pratt_label_sampling_collision_pair
#print axioms pratt_label_sampling_collision_mass
end
end Pratt
