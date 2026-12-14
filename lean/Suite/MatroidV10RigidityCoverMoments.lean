import Suite.MatroidV10RigidityOutsideCount
import Suite.MatroidV10RigidityUnusedMoments

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

/-- Every additional k-partite edge hitting all exact plane lines is
    identical to one of them. No omitted or zero-weight edge is missed. -/
theorem rigidity_cover_edge_is_supported
    (edge : E → Finset V) (col : V → C)
    (d : ℕ) (hd : 2 ≤ d) (hCard : Fintype.card E=d*d)
    (hEdge : ∀ e, (edge e).card=d+1)
    (W : Finset V) (hWcard : W.card=d+1) (hWCol : Set.InjOn col (↑W : Set V))
    (hHit : ∀ e, ∃ v, v∈W ∧ v∈edge e)
    (hDegree : ∀ v, (∃ e, v∈edge e) → (FKS.vertexRow edge v).card=d)
    (hPair : ∀ a b, (∃ e, a∈edge e) → (∃ e, b∈edge e) → col a≠col b →
      ∃! e, a∈edge e ∧ b∈edge e) : ∃ e, edge e=W := by
  classical
  let k : ℕ := d+1
  let t (e : E) := (W.filter (fun v => v∈edge e)).card
  let counts (a b : V) := (Finset.univ.filter (fun e : E => a∈edge e ∧ b∈edge e)).card
  have hUsed := rigidity_cover_uses_only_plane_points edge col d hd hCard W hWcard hWCol hHit hDegree hPair
  have hSum : (∑ e : E,t e)=k*d := by
    simp only [t,Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
    have hvis : (∑ v ∈ W,∑ e : E,if v∈edge e then (1:ℕ) else 0) = ∑ v ∈ W,d := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact hDegree v (hUsed v hv)
    rw [hvis,Finset.sum_const,nsmul_eq_mul,hWcard]
    rfl
  have hCount2 (a b : V) (ha : a∈W) (hb : b∈W) : counts a b = if a=b then d else 1 := by
    by_cases hab : a=b
    · subst b
      simp only [counts,true_iff,if_true,and_self]
      exact hDegree a (hUsed a ha)
    · obtain ⟨e,he,hu⟩ := hPair a b (hUsed a ha) (hUsed b hb) (fun h => hab (hWCol ha hb h))
      have hEq : Finset.univ.filter (fun f : E => a∈edge f ∧ b∈edge f) = {e} := by
        ext f
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        exact ⟨fun h => hu f h,fun h => h.symm ▸ he⟩
      rw [if_neg hab]
      simp [counts,hEq]
  have hPairSum : (∑ a ∈ W,∑ b ∈ W,counts a b) = k*(d+(k-1)) := by
    have hh (a : V) (ha : a∈W) : (∑ b ∈ W,counts a b) = d+(k-1) := by
      have hB : (∑ b ∈ W.erase a,counts a b) = k-1 := by
        trans ∑ _ ∈ W.erase a,(1:ℕ)
        · apply Finset.sum_congr rfl
          intro b hb
          obtain ⟨hneq,hb'⟩ := Finset.mem_erase.mp hb
          rw [hCount2 a b ha hb',if_neg (Ne.symm hneq)]
        · simp [Finset.card_erase_of_mem ha,hWcard,k]
      rw [← Finset.sum_erase_add _ _ ha,hB,hCount2 a a ha ha,if_pos rfl,add_comm]
    have hRep : (∑ a ∈ W,∑ b ∈ W,counts a b) = ∑ a ∈ W,(d+(k-1)) :=
      Finset.sum_congr rfl (fun a ha => hh a ha)
    rw [hRep,Finset.sum_const,nsmul_eq_mul,hWcard]
    rfl
  have hMoment2 : (∑ e : E,t e*t e) = k*(d+(k-1)) := by
    have hprod (e : E) :
        t e*t e = ((W ×ˢ W).filter (fun ab => ab.1∈edge e ∧ ab.2∈edge e)).card := by
      have hd' : ((W.filter (fun v => v∈edge e)) ×ˢ (W.filter (fun v => v∈edge e))) =
          (W ×ˢ W).filter (fun ab => ab.1∈edge e ∧ ab.2∈edge e) := by
        ext ab
        simp only [Finset.mem_filter,Finset.mem_product]
        tauto
      rw [← hd',Finset.card_product]
    simp_rw [hprod,Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
    change (∑ ab ∈ W ×ˢ W, ∑ e : E, if ab.1∈edge e ∧ ab.2∈edge e then (1:ℕ) else 0) = _
    have hh : (∑ ab ∈ W ×ˢ W, ∑ e : E, if ab.1∈edge e ∧ ab.2∈edge e then (1:ℕ) else 0) =
        ∑ ab ∈ W ×ˢ W,counts ab.1 ab.2 := by
      apply Finset.sum_congr rfl
      intro ab _
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      rfl
    rw [hh,Finset.sum_product',hPairSum]
  let T (e : E) := (t e : ℝ)
  have hk : (1:ℝ) < k := by
    exact_mod_cast (show 1 < k by unfold k; omega)
  have hBounds (e : E) : 1 ≤ T e ∧ T e ≤ k := by
    constructor
    · have hNat : 1 ≤ t e := Finset.card_pos.mpr ((hHit e).imp (fun v h => Finset.mem_filter.mpr h))
      dsimp [T]
      exact_mod_cast hNat
    · have hNat : t e ≤ k := by
        have h := Finset.card_filter_le W (fun v => v∈edge e)
        rw [hWcard] at h
        exact h
      dsimp [T]
      exact_mod_cast hNat
  have hFirst : (∑ e : E,(T e-1))=(k:ℝ)-1 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hCard]
    have hh : (∑ e : E,T e)=(k:ℝ)*(d:ℝ) := by
      dsimp [T]
      exact_mod_cast hSum
    rw [hh]
    simp [k,Nat.cast_mul]
    ring
  have hSecond : (∑ e : E,T e*(T e-1))=(k:ℝ)*((k:ℝ)-1) := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
    have h₁ : (∑ e : E,T e)=(k:ℝ)*(d:ℝ) := by
      dsimp [T]
      exact_mod_cast hSum
    have h₂ : (∑ e : E,T e*T e)=(k:ℝ)*((d:ℝ)+((k:ℝ)-1)) := by
      have hLift : ((∑ e : E,t e*t e : ℕ):ℝ) = ((k*(d+(k-1)):ℕ):ℝ) := by rw [hMoment2]
      simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega : 1≤k),Nat.cast_one,T] using hLift
    rw [h₁,h₂]
    ring
  obtain ⟨_,e,hEquality⟩ := rigidity_two_moments_force_line T (k:ℝ) hk hBounds hFirst hSecond
  dsimp only [T] at hEquality
  have hT : t e=k := by exact_mod_cast hEquality
  have hWV : W.filter (fun v => v∈edge e) = W := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset _ _) (by rw [hWcard]; exact hT.ge)
  have hSub : W⊆edge e := by
    intro v hv
    exact (Finset.mem_filter.mp (hWV.symm ▸ hv)).2
  exact ⟨e,(Finset.eq_of_subset_of_card_le hSub (by rw [hWcard,hEdge])).symm⟩

#print axioms rigidity_cover_edge_is_supported
end
end MatroidBounds
