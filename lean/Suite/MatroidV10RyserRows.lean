import Suite.MatroidV10RyserDegree
import Suite.MatroidV10RyserExtreme

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C] [DecidableEq E] [DecidableEq V]

/-- Formalizes the intersecting fractional Ryser counting argument at a
    strictly positive extreme feasible point, using real color rows. -/
theorem ryser_intersecting_positive_extreme
    (edge : E → Finset V) (col : V → C) (c₀ c₁ : C) (hc : c₀ ≠ c₁)
    (k : ℕ) (hk : 1 < k) (hEdge : ∀ e, (edge e).card = k)
    (hColor : ∀ (e : E) (c : C), ∃! v, v ∈ edge e ∧ col v = c)
    (hi : ∀ e f, ∃ v, v ∈ edge e ∧ v ∈ edge f)
    (x : E → ℝ)
    (hx : RankFeasible (FKS.vertexRow edge) (fun _ => 1) x)
    (hpos : ∀ e, 0 < x e)
    (hext : ∀ y z, RankFeasible (FKS.vertexRow edge) (fun _ => 1) y →
      RankFeasible (FKS.vertexRow edge) (fun _ => 1) z →
      (∀ e, x e = (y e+z e)/2) → y = x ∧ z = x) :
    (∑ e : E, x e) ≤ ((k-1 : ℕ):ℝ) := by
  classical
  by_contra! hbad
  have hk' : ((k-1 : ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hsmall e : ((k-1 : ℕ):ℝ) * x e < 1 := by
    have h := intersecting_weight_cap edge x hx.1 hx.2 hi e
    rw [hEdge e] at h
    linarith only [h,hbad,hk']
  obtain ⟨hCard,hActive⟩ := positive_extreme_rows_cover_all_nonisolated edge x k hk hEdge hx hpos hext hsmall
  let row := FKS.vertexRow edge
  let T : Type := {v : V // rankLoad x (row v) = 1}
  let L := traceLinear (fun t : T => row t.val)
  have hLi : Function.Injective L := active_trace_injective row (fun _ => 1) x hx hpos hext
  have hDim : Module.finrank ℝ (E → ℝ) = Module.finrank ℝ (T → ℝ) := by simpa using hCard.symm
  have hLs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hLi
  let Tcol (c : C) : Finset T := Finset.univ.filter (fun t => col t.val = c)
  have hColored (f : E → ℝ) (c : C) : (∑ t ∈ Tcol c, L f t) = ∑ e : E, f e := by
    change (∑ t ∈ Tcol c, ∑ e ∈ FKS.vertexRow edge t.val, f e) = _
    simp only [FKS.vertexRow,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    obtain ⟨v,hv,huniq⟩ := hColor e c
    have hv' : rankLoad x (row v) = 1 := hActive v (by
      exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv.1⟩⟩)
    let t : T := ⟨v,hv'⟩
    rw [Finset.sum_eq_single t]
    · simp [t,hv.1]
    · intro w hw hwt
      have hwc : col w.val = c := (Finset.mem_filter.mp hw).2
      have hwe : w.val ∉ edge e := fun hm => hwt (Subtype.ext (huniq _ ⟨hm,hwc⟩))
      simp [hwe]
    · intro ht
      exact (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv.2⟩)).elim
  have hNE : Nonempty E := by
    by_contra h
    letI : IsEmpty E := not_nonempty_iff.mp h
    have hzero : (∑ e : E, x e) = 0 := Finset.sum_of_isEmpty _
    exact (not_lt_of_ge (Nat.cast_nonneg _)) (hzero ▸ hbad)
  let e₀ : E := Classical.choice hNE
  obtain ⟨v₀,hv₀,_⟩ := hColor e₀ c₀
  have hAct₀ : rankLoad x (row v₀) = 1 := hActive v₀
    ⟨e₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv₀.1⟩⟩
  let t₀ : T := ⟨v₀,hAct₀⟩
  let g : T → ℝ := fun t => if t = t₀ then 1 else 0
  obtain ⟨f,hfg⟩ := hLs g
  have h0 := hColored f c₀
  have h1 := hColored f c₁
  change (∑ t ∈ Tcol c₀, (L f) t) = _ at h0
  change (∑ t ∈ Tcol c₁, (L f) t) = _ at h1
  rw [hfg] at h0 h1
  have ht₀ : t₀ ∈ Tcol c₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv₀.2⟩
  have ht₁ : t₀ ∉ Tcol c₁ := fun h => hc (hv₀.2.symm.trans (Finset.mem_filter.mp h).2)
  have hzero : (∑ t ∈ Tcol c₁, g t) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have hne : t ≠ t₀ := by
      intro h
      subst t
      exact ht₁ ht
    simp [g,hne]
  have hone : (∑ t ∈ Tcol c₀, g t) = 1 := by
    rw [Finset.sum_eq_single_of_mem t₀ ht₀]
    · simp [g]
    · intro t _ ht
      exact if_neg ht
  linarith only [h0,h1,hzero,hone]

#print axioms ryser_intersecting_positive_extreme
end
end MatroidBounds
