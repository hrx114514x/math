import Suite.MatroidV10RigidityGroupDimension
import Suite.MatroidV10RigidityGoodFamilies

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E D C A : Type} [Fintype E] [Fintype D] [Fintype C] [Fintype A] [DecidableEq E]

theorem good_group_color_dimension
    (block : D → Finset E) (color : D → C) (Large : E → Prop)
    (S : A → Finset E)
    (hNon : ∀ i, (S i).Nonempty)
    (hDis : ∀ i j, i≠j → Disjoint (S i) (S j))
    (hLarge : ∀ i e, e∈S i → Large e)
    (hUnique : ∀ v w, color v=color w → ∀ e, e∈block v → e∈block w → v=w)
    (complete : A → C → Prop)
    (hFull : ∀ i c, complete i c → ∀ e∈S i, ∃ v, color v=c ∧ e∈block v)
    (hCapture : ∀ i c, complete i c → ∀ v, color v=c → ∀ e∈S i, e∈block v →
      ∀ f, Large f → f∈block v → f∈S i)
    (hinj : Function.Injective (traceLinear block))
    [DecidablePred Large] [DecidablePred (fun u : A × C => complete u.1 u.2)] :
    Fintype.card {e // Large e} + Fintype.card {u : A × C // complete u.1 u.2} ≤
      Fintype.card D + Fintype.card A := by
  classical
  let X := {e : E // Large e}
  let K := {u : A × C // complete u.1 u.2}
  let row (v : D) := (block v).subtype Large
  let rows (u : K) := Finset.univ.filter (fun v => color v=u.val.2 ∧ ∃ e∈S u.val.1,e∈block v)
  let owner (u : K) := u.val.1
  have hn (i : K) : (rows i).Nonempty := by
    obtain ⟨e,he⟩ := hNon i.val.1
    obtain ⟨v,hc,hv⟩ := hFull i.val.1 i.val.2 i.property e he
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,⟨e,he,hv⟩⟩⟩
  have hd (i j : K) (hij : i≠j) : Disjoint (rows i) (rows j) := by
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨_,hc,⟨e,he,hev⟩⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,hc',⟨f,hf,hfv⟩⟩ := Finset.mem_filter.mp hj
    have hf' := hCapture i.val.1 i.val.2 i.property v hc e he hev f (hLarge _ _ hf) hfv
    have hne : i.val.1≠j.val.1 := fun h => hij (Subtype.ext (Prod.ext h (hc.symm.trans hc')))
    exact Finset.disjoint_left.mp (hDis _ _ hne) hf' hf
  have hSum (i : K) (x : X → ℝ) :
      (∑ v ∈ rows i, rankLoad x (row v)) = ∑ e : X, if e.val∈S i.val.1 then x e else 0 := by
    have hr (v : D) : rankLoad x (row v) = ∑ e : X, if e.val∈block v then x e else 0 := by
      have hh : row v = Finset.univ.filter (fun e : X => e.val∈block v) := by
        ext e
        simp [row]
      simp only [rankLoad,hh,Finset.sum_filter]
    simp_rw [hr]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e.val∈S i.val.1
    · obtain ⟨v,hc,hv⟩ := hFull i.val.1 i.val.2 i.property e.val he
      have hm : v∈rows i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,⟨e.val,he,hv⟩⟩
      rw [Finset.sum_eq_single_of_mem v hm]
      · simp [he,hv]
      · intro w hw hne
        have hwc := (Finset.mem_filter.mp hw).2.1
        have hnot : e.val∉block w := fun h => hne (hUnique w v (hwc.trans hc.symm) _ h hv)
        simp [hnot]
    · have h0 (v : D) (hv : v∈rows i) : e.val∉block v := by
        obtain ⟨_,hc,⟨f,hf,hfv⟩⟩ := Finset.mem_filter.mp hv
        exact fun hm => he (hCapture i.val.1 i.val.2 i.property v hc f hf hfv e.val e.property hm)
      rw [if_neg he]
      apply Finset.sum_eq_zero
      exact fun v hv => if_neg (h0 v hv)
  have hI : Function.Injective (traceLinear row) := by
    intro x y hxy
    let ex (z : X → ℝ) (e : E) : ℝ := if h : Large e then z ⟨e,h⟩ else 0
    have heq (z : X → ℝ) (v : D) : rankLoad (ex z) (block v) = rankLoad z (row v) := by
      unfold rankLoad
      change (∑ e ∈ block v, if h : Large e then z ⟨e,h⟩ else 0) = _
      have hh : (∑ e ∈ row v,z e) = ∑ e ∈ row v,ex z e.val := by
        apply Finset.sum_congr rfl
        intro e _
        simp [ex,e.property]
      rw [hh]
      unfold row
      rw [Finset.sum_subtype_eq_sum_filter,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : Large e <;> simp [ex,h]
    have he : traceLinear block (ex x)=traceLinear block (ex y) := by
      funext v
      change rankLoad (ex x) (block v)=rankLoad (ex y) (block v)
      rw [heq,heq]
      exact congrFun hxy v
    funext e
    simpa only [ex,dif_pos e.property] using congrFun (hinj he) e.val
  exact disjoint_group_row_dimension row rows owner hn hd
    (fun i j h z => by rw [hSum,hSum]; simp only [owner] at h; rw [h]) hI

#print axioms good_group_color_dimension
end
end MatroidBounds
