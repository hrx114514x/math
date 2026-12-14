import Suite.FKSSamplingCapacityOrdinal

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 4000000

def capGridRawSlotLoad {m : ℕ} (T : Finset (Fin m)) (x : Fin m→ℕ)
    (p : Fin m→ℕ) (j : ℕ) : ℕ :=
  ∑ e∈T,if p e=j then x e else 0

def capGridSpecialPlace {m : ℕ} (T : Finset (Fin m)) (x : Fin m→ℕ)
    (D B u : ℕ) (head : Fin m) (e : Fin m) : ℕ :=
  if B=0 then 0
  else if B=1 then
    if (∑ z∈T,x z)≤D then 1 else if e=head then 1 else 0
  else
    let S := T.erase head
    let l := (capGridPack S x D).1
    let j := capGridBinOrdinal (S.image l) (l e)
    if x head≤u then if e=head then 0 else 1+j
    else if e=head then 1 else 2+j

private theorem cap_grid_const_load {m : ℕ} (T : Finset (Fin m)) (x : Fin m→ℕ) (k j : ℕ) :
    capGridRawSlotLoad T x (fun _=>k) j=(if k=j then (∑ e∈T,x e) else 0) := by
  unfold capGridRawSlotLoad
  by_cases H : k=j <;> simp [H]

private theorem cap_grid_tail_offset_load {m b : ℕ} (T : Finset (Fin m)) (x : Fin m→ℕ)
    (D : ℕ) (l : Fin m→Fin m) (hN : (T.image l).card≤b) (hP : CapGridUnitPacking T x D l)
    (off j : ℕ) :
    capGridRawSlotLoad T x (fun e=>off+capGridBinOrdinal (T.image l) (l e)) j≤D := by
  classical
  by_cases H : off≤j ∧ j<off+b
  · let a : Fin b := ⟨j-off,by omega⟩
    have he (e : ↥T) : off+capGridBinOrdinal (T.image l) (l e.val)=j ↔
        capGridNumberedPlacement T l hN e=a := by
      change off+capGridBinOrdinal (T.image l) (l e.val)=j ↔
        (⟨capGridBinOrdinal (T.image l) (l e.val),_⟩:Fin b)=a
      rw [Fin.ext_iff]
      change off+capGridBinOrdinal (T.image l) (l e.val)=j ↔
        capGridBinOrdinal (T.image l) (l e.val)=j-off
      omega
    unfold capGridRawSlotLoad
    rw [Finset.sum_subtype T (fun _=>Iff.rfl)]
    simp_rw [he]
    exact cap_grid_numbered_load T x D l hN hP a
  · unfold capGridRawSlotLoad
    have H0 : (∑ e∈T,if off+capGridBinOrdinal (T.image l) (l e)=j then x e else 0)=0 := by
      apply Finset.sum_eq_zero
      intro e he
      apply if_neg
      intro h
      have hL := (cap_grid_bin_ordinal_bound _ _ (Finset.mem_image_of_mem l he)).trans_le hN
      apply H
      omega
    rw [H0]
    exact Nat.zero_le D

theorem cap_grid_special_place_correct {m : ℕ} (T : Finset (Fin m)) (x : Fin m→ℕ)
    (D B u : ℕ) (head : Fin m) (he : head∈T)
    (hD : 0<D) (hu : u≤D) (hx : ∀ e∈T,x e≤D)
    (fit : x head+2*(∑ e∈T.erase head,x e)≤B*D+u) :
    (∀ e∈T,capGridSpecialPlace T x D B u head e<B+1) ∧
      ∀ j<B+1,capGridRawSlotLoad T x (capGridSpecialPlace T x D B u head) j≤
        if j=0 then u else D := by
  classical
  let S := T.erase head
  have hEq : (∑ e∈S,x e)+x head=∑ e∈T,x e :=
    Finset.sum_erase_add T x he
  change x head+2*(∑ e∈S,x e)≤B*D+u at fit
  have hS (e : Fin m) (h : e∈S) : x e≤D := hx e (Finset.mem_erase.mp h).2
  have headD := hx head he
  by_cases hB : B=0
  · subst B
    have ht : (∑ e∈T,x e)≤u := by
      change x head+2*(∑ e∈S,x e)≤0*D+u at fit
      simp only [zero_mul,zero_add] at fit
      omega
    have hp : capGridSpecialPlace T x D 0 u head=(fun _=>0) := by funext e; simp [capGridSpecialPlace]
    rw [hp]
    refine ⟨fun _ _=>by norm_num,?_⟩
    intro j hj
    have hj' : j=0 := by omega
    simpa only [hj',cap_grid_const_load,if_true,eq_self] using ht
  · by_cases hB' : B=1
    · subst B
      by_cases hAll : (∑ e∈T,x e)≤D
      · have hp : capGridSpecialPlace T x D 1 u head=(fun _=>1) := by
          funext e
          simp [capGridSpecialPlace,hAll]
        rw [hp]
        refine ⟨fun _ _=>by norm_num,?_⟩
        intro j hj
        rw [cap_grid_const_load]
        by_cases hj' : j=0
        · simp [hj']
        · have hj'' : j=1 := by omega
          simpa [hj''] using hAll
      · have hp : capGridSpecialPlace T x D 1 u head=(fun e=>if e=head then 1 else 0) := by
          funext e
          simp [capGridSpecialPlace,hAll]
        rw [hp]
        refine ⟨fun e _=>by dsimp only; split <;> decide,?_⟩
        intro j hj
        have ht : (∑ e∈S,x e)≤u := by
          change x head+2*(∑ e∈S,x e)≤1*D+u at fit
          simp only [one_mul] at fit
          omega
        rw [capGridRawSlotLoad,←Finset.sum_erase_add T _ he]
        have H : (∑ e∈S,if (if e=head then 1 else 0)=j then x e else 0)=
            ∑ e∈S,if 0=j then x e else 0 := by
          apply Finset.sum_congr rfl
          intro e hf
          rw [if_neg (Finset.mem_erase.mp hf).1]
        change (∑ e∈S,if (if e=head then 1 else 0)=j then x e else 0)+
          (if (if head=head then 1 else 0)=j then x head else 0) ≤ (if j=0 then u else D)
        rw [H]
        by_cases hj' : j=0
        · simpa [hj'] using ht
        · have hj'' : j=1 := by omega
          simpa [hj''] using headD
    · have hB₂ : 2≤B := by omega
      let l := (capGridPack S x D).1
      by_cases H : x head≤u
      · have hT : 2*(∑ e∈S,x e)≤(B+1)*D := by rw [Nat.add_mul,one_mul]; omega
        obtain ⟨hP,hN,_⟩ := cap_grid_pack_half_total S x D (B+1) hD hS (by omega) hT
        have hNb : (S.image l).card≤B := by simpa [l] using hN
        refine ⟨?_,?_⟩
        · intro e hf
          simp only [capGridSpecialPlace,hB,hB',H,if_false,if_true]
          by_cases eq : e=head
          · simp [eq]
          · have heS : e∈S := Finset.mem_erase.mpr ⟨eq,hf⟩
            have ht := (cap_grid_bin_ordinal_bound (S.image l) (l e) (Finset.mem_image_of_mem l heS)).trans_le hNb
            change (if e=head then 0 else 1+capGridBinOrdinal (S.image l) (l e)) < B+1
            rw [if_neg eq]
            omega
        · intro j hj
          rw [capGridRawSlotLoad,←Finset.sum_erase_add T _ he]
          simp only [capGridSpecialPlace,hB,hB',H,if_false,if_true,eq_self]
          have hEq' : (∑ e∈S,if (if e=head then 0 else 1+capGridBinOrdinal (S.image l) (l e))=j then x e else 0)=
              capGridRawSlotLoad S x (fun e=>1+capGridBinOrdinal (S.image l) (l e)) j := by
            apply Finset.sum_congr rfl
            intro e hf
            rw [if_neg (Finset.mem_erase.mp hf).1]
          change (∑ e∈S,if (if e=head then 0 else 1+capGridBinOrdinal (S.image l) (l e))=j then x e else 0)+
            (if 0=j then x head else 0) ≤ (if j=0 then u else D)
          rw [hEq']
          by_cases hj' : j=0
          · subst j
            simpa [capGridRawSlotLoad] using H
          · rw [if_neg hj',if_neg (Ne.symm hj'),add_zero]
            exact cap_grid_tail_offset_load S x D l hNb hP 1 j
      · have hT : 2*(∑ e∈S,x e)≤B*D := by omega
        obtain ⟨hP,hN,_⟩ := cap_grid_pack_half_total S x D B hD hS hB₂ hT
        have hNb : (S.image l).card≤B-1 := hN
        refine ⟨?_,?_⟩
        · intro e hf
          simp only [capGridSpecialPlace,hB,hB',H,if_false]
          by_cases eq : e=head
          · simp [eq]
            omega
          · have heS : e∈S := Finset.mem_erase.mpr ⟨eq,hf⟩
            have ht := (cap_grid_bin_ordinal_bound (S.image l) (l e) (Finset.mem_image_of_mem l heS)).trans_le hNb
            change (if e=head then 1 else 2+capGridBinOrdinal (S.image l) (l e)) < B+1
            rw [if_neg eq]
            omega
        · intro j hj
          rw [capGridRawSlotLoad,←Finset.sum_erase_add T _ he]
          simp only [capGridSpecialPlace,hB,hB',H,if_false,if_true,eq_self]
          have hEq' : (∑ e∈S,if (if e=head then 1 else 2+capGridBinOrdinal (S.image l) (l e))=j then x e else 0)=
              capGridRawSlotLoad S x (fun e=>2+capGridBinOrdinal (S.image l) (l e)) j := by
            apply Finset.sum_congr rfl
            intro e hf
            rw [if_neg (Finset.mem_erase.mp hf).1]
          change (∑ e∈S,if (if e=head then 1 else 2+capGridBinOrdinal (S.image l) (l e))=j then x e else 0)+
            (if 1=j then x head else 0) ≤ (if j=0 then u else D)
          rw [hEq']
          by_cases hj' : j=0
          · subst j
            simp [capGridRawSlotLoad]
          · by_cases hj'' : j=1
            · subst j
              simpa [capGridRawSlotLoad,show ∀ i : ℕ,2+i≠1 by omega] using headD
            · rw [if_neg hj',if_neg (Ne.symm hj''),add_zero]
              exact cap_grid_tail_offset_load S x D l hNb hP 2 j

#print axioms cap_grid_special_place_correct
end FKS
