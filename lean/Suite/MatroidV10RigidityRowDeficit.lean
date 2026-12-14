import Suite.MatroidV10RigidityLoads

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C] [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- Remove one row for every complete color except a reference color.
    Recover each deleted row by the equality of the color row sums.
    This is the real row-dependency correction, not a dimension premise. -/
theorem tight_row_dimension_with_complete_colors
    (row : V → Finset E) (col : V → C)
    (A : Finset V) (complete : Finset C)
    (hNon : ∀ c ∈ complete, (A.filter (fun v => col v=c)).Nonempty)
    (hSum : ∀ c∈complete, ∀ x : E → ℝ,
      (∑ v ∈ A.filter (fun v => col v=c),rankLoad x (row v)) = ∑ e : E,x e)
    (hInj : Function.Injective (fun x : E → ℝ => fun v : {v : V // v∈A} => rankLoad x (row v.val))) :
    Fintype.card E + complete.card ≤ A.card + 1 := by
  classical
  by_cases hNo : complete.Nonempty
  · obtain ⟨c₀,hc₀⟩ := hNo
    obtain ⟨v₀,hv₀⟩ := hNon c₀ hc₀
    let choose (c : C) : V := if h : c∈complete then (hNon c h).choose else v₀
    have hSel (c : C) (hc : c∈complete) : choose c ∈ A ∧ col (choose c)=c := by
      have hh := (hNon c hc).choose_spec
      simp only [Finset.mem_filter] at hh
      simpa [choose,hc] using hh
    let B := (complete.erase c₀).image choose
    have hBA : B ⊆ A := by
      intro v hv
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hv
      exact (hSel c (Finset.mem_erase.mp hc).2).1
    let K := A \ B
    have hKeep (v : V) (hv : v ∈ A) (h0 : col v=c₀) : v∈K := by
      refine Finset.mem_sdiff.mpr ⟨hv,?_⟩
      intro h
      obtain ⟨c,hc,hv'⟩ := Finset.mem_image.mp h
      exact (Finset.mem_erase.mp hc).1
        (((hSel c (Finset.mem_erase.mp hc).2).2).symm.trans ((congrArg col hv').trans h0))
    let L := traceLinear (fun v : {v : V // v∈K} => row v.val)
    have hSafe : Function.Injective L := by
      intro x y hxy
      have hEq (v : V) (hv : v∈K) : rankLoad x (row v) = rankLoad y (row v) :=
        congrFun hxy ⟨v,hv⟩
      have hBase : (∑ e : E,x e) = ∑ e : E,y e := by
        rw [← hSum c₀ hc₀ x,← hSum c₀ hc₀ y]
        exact Finset.sum_congr rfl (fun v hv => hEq _ (hKeep _ (Finset.mem_filter.mp hv).1
          (Finset.mem_filter.mp hv).2))
      apply hInj
      funext v
      change rankLoad x (row v.val) = rankLoad y (row v.val)
      by_cases hv : v.val ∈ B
      · obtain ⟨c,hc,hvc⟩ := Finset.mem_image.mp hv
        have hcA := (Finset.mem_erase.mp hc).2
        have hCol : col v.val=c := (congrArg col hvc).symm.trans (hSel c hcA).2
        let Crows := A.filter (fun v => col v=c)
        have hV : v.val ∈ Crows := Finset.mem_filter.mpr ⟨v.property,hCol⟩
        have hE : (∑ z ∈ Crows.erase v.val, rankLoad x (row z)) =
            ∑ z ∈ Crows.erase v.val, rankLoad y (row z) := by
          apply Finset.sum_congr rfl
          intro z hz
          obtain ⟨hne,hMem⟩ := Finset.mem_erase.mp hz
          apply hEq z
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hMem).1,?_⟩
          intro hzB
          obtain ⟨j,hj,hJz⟩ := Finset.mem_image.mp hzB
          have hjA := (Finset.mem_erase.mp hj).2
          have hjc : j=c := ((hSel j hjA).2).symm.trans ((congrArg col hJz).trans (Finset.mem_filter.mp hMem).2)
          subst j
          exact hne (hJz.symm.trans hvc)
        have hx := Finset.sum_erase_add Crows (fun z => rankLoad x (row z)) hV
        have hy := Finset.sum_erase_add Crows (fun z => rankLoad y (row z)) hV
        change _ = ∑ z ∈ A.filter (fun v => col v=c),rankLoad x (row z) at hx
        change _ = ∑ z ∈ A.filter (fun v => col v=c),rankLoad y (row z) at hy
        rw [hSum c hcA x] at hx
        rw [hSum c hcA y] at hy
        linarith only [hx,hy,hE,hBase]
      · exact hEq _ (Finset.mem_sdiff.mpr ⟨v.property,hv⟩)
    have hCount : Fintype.card E ≤ K.card := by
      have h := LinearMap.finrank_le_finrank_of_injective hSafe
      simpa using h
    have hBsize : B.card + 1 = complete.card := by
      have hinj : Set.InjOn choose (↑(complete.erase c₀) : Set C) := by
        intro a ha b hb hab
        exact ((hSel a (Finset.mem_erase.mp ha).2).2).symm.trans
          ((congrArg col hab).trans (hSel b (Finset.mem_erase.mp hb).2).2)
      unfold B
      rw [Finset.card_image_of_injOn hinj,Finset.card_erase_of_mem hc₀]
      have hp : 0 < complete.card := Finset.card_pos.mpr ⟨c₀,hc₀⟩
      omega
    have hKsize : K.card = A.card-B.card := Finset.card_sdiff hBA
    have hLe : B.card ≤ A.card := Finset.card_le_card hBA
    omega
  · have h' : Function.Injective (traceLinear (fun v : {v : V // v∈A} => row v.val)) := hInj
    have h : Fintype.card E ≤ A.card := by
      simpa using LinearMap.finrank_le_finrank_of_injective h'
    have h0 : complete = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNo
    rw [h0,Finset.card_empty]
    omega

#print axioms tight_row_dimension_with_complete_colors
end
end MatroidBounds
