import Suite.MatroidV10RigidityRowDeficit
import Suite.MatroidV10RigidityUniform

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C] [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- An extreme exact optimum d has precisely d² positive edge labels.
    The complete-color row dependencies are proved and counted. -/
theorem rigidity_exact_support_size
    (edge : E → Finset V) (col : V → C)
    (d : ℕ) (hd : 2 ≤ d) (hColors : Fintype.card C=d+1)
    (hEdge : ∀ e, (edge e).card=d+1)
    (hColor : ∀ e c, ∃! v, v ∈ edge e ∧ col v=c)
    (hInt : ∀ e g, ∃ v, v∈edge e ∧ v∈edge g)
    (x : E → ℝ)
    (hx : RankFeasible (FKS.vertexRow edge) (fun _ => 1) x)
    (hpos : ∀ e, 0 < x e)
    (hext : ∀ y z, RankFeasible (FKS.vertexRow edge) (fun _ => 1) y →
      RankFeasible (FKS.vertexRow edge) (fun _ => 1) z →
      (∀ e, x e = (y e+z e)/2) → y = x ∧ z = x)
    (hWeight : (∑ e : E,x e) = (d:ℝ)) :
    Fintype.card E = d*d := by
  classical
  let row := FKS.vertexRow edge
  let T := Finset.univ.filter (fun v : V => rankLoad x (row v)=1)
  let TC (c : C) := T.filter (fun v => col v=c)
  let AC (c : C) := Finset.univ.filter (fun v : V => col v=c)
  let complete := Finset.univ.filter (fun c : C => (TC c).card=d)
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hdPos : 0 < (d:ℝ) := by linarith
  have hCap (e : E) : (d:ℝ)*x e ≤ 1 := by
    have h := intersecting_weight_cap edge x hx.1 hx.2 hInt e
    simp only [hEdge,hWeight,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
    linarith only [h]
  have hLower : d*d ≤ Fintype.card E := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hCap e)
    rw [← Finset.mul_sum,hWeight] at hh
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hh
    exact_mod_cast hh
  have hACLoad (c : C) : (∑ v ∈ AC c,rankLoad x (row v)) = d :=
    (rigidity_row_loads_per_color edge col hColor x c).trans hWeight
  have hTCLoad (c : C) : (∑ v ∈ TC c,rankLoad x (row v)) = (TC c).card := by
    trans ∑ _v ∈ TC c,(1:ℝ)
    · exact Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2)
    · simp
  have hSub (c : C) : TC c ⊆ AC c := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩
  have hColorBound (c : C) : (TC c).card ≤ d := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (hSub c)
      (f := fun v => rankLoad x (row v)) (fun v _ _ => Finset.sum_nonneg (fun e _ => hx.1 e))
    rw [hTCLoad,hACLoad] at h
    exact_mod_cast h
  have hNon (c : C) (hc : c∈complete) : (TC c).Nonempty := by
    apply Finset.card_pos.mp
    change 0 < (TC c).card
    rw [(Finset.mem_filter.mp hc).2]
    omega
  have hComplete : ∀ (c : C) (hc : c∈complete) (e : E) (v : V), v∈edge e → col v=c → v∈TC c := by
    intro c hc e v he hv
    apply Classical.byContradiction
    intro hmiss
    have hZ : (∑ w ∈ AC c \ TC c,rankLoad x (row w)) = 0 := by
      have h := Finset.sum_sdiff (f := fun v => rankLoad x (row v)) (hSub c)
      dsimp only at h
      rw [hACLoad,hTCLoad,(Finset.mem_filter.mp hc).2] at h
      linarith only [h]
    have hV : v∈AC c \ TC c := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,hmiss⟩
    have hVrow : e∈row v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    have hVpos : 0 < rankLoad x (row v) := (hpos e).trans_le
      (Finset.single_le_sum (f := x) (fun g _ => hx.1 g) hVrow)
    have hVupper := Finset.single_le_sum (f := fun v => rankLoad x (row v))
      (fun w _ => Finset.sum_nonneg (fun z _ => hx.1 z)) hV
    rw [hZ] at hVupper
    exact (not_lt_of_ge hVupper) hVpos
  have hSums (c : C) (hc : c∈complete) (y : E → ℝ) :
      (∑ v ∈ TC c,rankLoad y (row v)) = ∑ e : E,y e := by
    have hRow (v : V) : rankLoad y (row v) = ∑ e : E, if v∈edge e then y e else 0 := by
      unfold rankLoad row FKS.vertexRow
      rw [Finset.sum_filter]
    simp_rw [hRow]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    obtain ⟨v,⟨hv,hvC⟩,hUni⟩ := hColor e c
    rw [Finset.sum_eq_single_of_mem v (hComplete c hc e v hv hvC)]
    · simp [hv]
    · intro w hw hne
      have hC := (Finset.mem_filter.mp hw).2
      have hh : w∉edge e := fun h => hne (hUni w ⟨h,hC⟩)
      simp [hh]
  have hInj : Function.Injective (fun y : E → ℝ => fun v : {v : V // v∈T} => rankLoad y (row v.val)) := by
    intro y z hy
    apply (active_trace_injective row (fun _ => 1) x hx hpos hext)
    funext v
    exact congrFun hy ⟨v.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v.property⟩⟩
  have hDim : Fintype.card E + complete.card ≤ T.card+1 :=
    tight_row_dimension_with_complete_colors row col T complete hNon hSums hInj
  have hRowCount : T.card ≤ Fintype.card C*(d-1)+complete.card := by
    have hTCtotal : (∑ c : C,(TC c).card)=T.card := by
      simpa [TC] using Finset.sum_card_fiberwise_eq_card_filter T (Finset.univ : Finset C) col
    have hInd (c : C) : (TC c).card ≤ (d-1)+(if c∈complete then 1 else 0) := by
      by_cases hc : c∈complete
      · rw [if_pos hc]
        have h := hColorBound c
        omega
      · rw [if_neg hc]
        have hh : (TC c).card≠d := fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        have h := hColorBound c
        omega
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hInd c)
    rw [hTCtotal,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
      ← Finset.sum_filter,Finset.filter_univ_mem,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh
  have hUpper : Fintype.card E ≤ Fintype.card C*(d-1)+1 := by omega
  rw [hColors] at hUpper
  have heq : (d+1)*(d-1)+1 = d*d := by
    have hreal : (((d+1:ℕ):ℝ)*((d-1:ℕ):ℝ))+1=(d:ℝ)*d := by
      rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub (show 1≤d by omega),Nat.cast_one]
      ring
    exact_mod_cast hreal
  rw [heq] at hUpper
  exact Nat.le_antisymm hUpper hLower

#print axioms rigidity_exact_support_size
end
end MatroidBounds
