import Suite.PrattResumeLabelMarkovQuantileStep
import Suite.PrattResumeLabelPathTelescope
import Mathlib.MeasureTheory.Constructions.Pi

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1900000

def prattWalkNext (c : ℕ→ℝ) (q : ℕ) (u : ℝ) : ℕ :=
  if q.Prime then prattLabelMarkovQuantile c q u else 2

def prattWalkWord (c : ℕ→ℝ) : ℕ→ℕ→(ℕ→ℝ)→List ℕ
  | 0,_,_ => []
  | n+1,q,U => let r := prattWalkNext c q (U 0)
    r::prattWalkWord c n r (fun j=>U (j+1))

def prattWalkLabel (c : ℕ→ℝ) (q : ℕ) (n : ℕ) (U : ℕ→ℝ) : ℕ :=
  (prattWalkWord c n q U).getLastD q

def prattWalkCell (c : ℕ→ℝ) : ℕ→List ℕ→ℕ→Set ℝ
  | _,[],_ => univ
  | q,r::_,0 => {u : ℝ | prattWalkNext c q u=r}
  | _,r::ws,n+1 => prattWalkCell c r ws n

theorem pratt_walk_word_length (c : ℕ→ℝ) (n q : ℕ) (U : ℕ→ℝ) :
    (prattWalkWord c n q U).length=n := by
  induction n generalizing q U with
  | zero => rfl
  | succ n ih => simp [prattWalkWord,ih]

theorem pratt_walk_label_shift (c : ℕ→ℝ) (q n : ℕ) (U : ℕ→ℝ) :
    prattWalkLabel c q (n+1) U=
      prattWalkLabel c (prattWalkNext c q (U 0)) n (fun j=>U (j+1)) := by
  unfold prattWalkLabel
  let r := prattWalkNext c q (U 0)
  let w := prattWalkWord c n r (fun j=>U (j+1))
  change (r::w).getLastD q=w.getLastD r
  cases w <;> rfl

theorem pratt_walk_label_step (c : ℕ→ℝ) (q n : ℕ) (U : ℕ→ℝ) :
    prattWalkLabel c q (n+1) U=prattWalkNext c (prattWalkLabel c q n U) (U n) := by
  induction n generalizing q U with
  | zero => rfl
  | succ n ih =>
    let r := prattWalkNext c q (U 0)
    let V (i : ℕ) := U (i+1)
    calc
      _ = prattWalkLabel c r (n+1) V := pratt_walk_label_shift c q (n+1) U
      _ = prattWalkNext c (prattWalkLabel c r n V) (V n) := ih r V
      _ = _ := by rw [pratt_walk_label_shift c q n U]

theorem pratt_walk_prefix_cylinder (c : ℕ→ℝ) (q : ℕ) (w : List ℕ) :
    {U : ℕ→ℝ | prattWalkWord c w.length q U=w}=
      Set.pi (↑(Finset.range w.length) : Set ℕ) (prattWalkCell c q w) := by
  induction w generalizing q with
  | nil => simp [prattWalkWord]
  | cons r w ih =>
    ext U
    simp only [mem_setOf_eq,prattWalkWord,List.length_cons,List.cons.injEq,Set.mem_pi,Finset.mem_coe,Finset.mem_range]
    have HH : prattWalkWord c w.length r (fun j=>U (j+1))=w ↔
        ∀ i : ℕ,i<w.length → U (i+1)∈prattWalkCell c r w i := by
      have HH := Set.ext_iff.mp (ih r) (fun j=>U (j+1))
      simpa only [mem_setOf_eq,Set.mem_pi,Finset.mem_coe,Finset.mem_range] using HH
    constructor
    · rintro ⟨H₁,H₂⟩
      rw [H₁] at H₂
      intro i hi
      cases i with
      | zero => exact H₁
      | succ i => exact HH.mp H₂ i (Nat.lt_of_succ_lt_succ hi)
    · intro H
      have hR : prattWalkNext c q (U 0)=r := H 0 (Nat.zero_lt_succ _)
      refine ⟨hR,?_⟩
      rw [hR]
      exact HH.mpr (fun i hi=>H (i+1) (Nat.succ_lt_succ hi))

theorem pratt_walk_prefix_next_cylinder (c : ℕ→ℝ) (q : ℕ) (w : List ℕ) (E : Set ℝ) :
    {U : ℕ→ℝ | prattWalkWord c w.length q U=w ∧ U w.length∈E}=
      Set.pi (↑(Finset.range (w.length+1)) : Set ℕ)
        (fun i=> if i=w.length then E else prattWalkCell c q w i) := by
  ext U
  have hW := Set.ext_iff.mp (pratt_walk_prefix_cylinder c q w) U
  simp only [mem_setOf_eq,Set.mem_pi,Finset.mem_coe,Finset.mem_range] at hW ⊢
  rw [hW]
  constructor
  · intro H i hi
    by_cases h : i=w.length
    · subst i; simpa only [if_pos rfl] using H.2
    · rw [if_neg h]
      exact H.1 i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) h)
  · intro H
    constructor
    · intro i hi
      simpa only [if_neg (ne_of_lt hi)] using H i (hi.trans (Nat.lt_succ_self _))
    · simpa only [if_pos rfl] using H w.length (Nat.lt_succ_self _)

theorem pratt_walk_word_is_up (c : ℕ→ℝ)
    (h₀ : ∀ q,q.Prime→∀ r,0≤prattLabelUpwardKernel c q r)
    (hS : ∀ q,q.Prime→HasSum (prattLabelUpwardKernel c q) 1)
    (hEdge : ∀ q,q.Prime→∀ r,prattLabelUpwardKernel c q r ≠ 0 → q∈children r ∧ r.Prime)
    (n q : ℕ) (hq : q.Prime) (U : ℕ→ℝ) (hU : ∀ j,U j∈Ioo (0:ℝ) 1) :
    prattLabelUpWord q (prattWalkWord c n q U) := by
  induction n generalizing q U with
  | zero => exact trivial
  | succ n ih =>
    let r := prattWalkNext c q (U 0)
    have hR : r=prattDiscreteQuantile (prattLabelUpwardKernel c q) (U 0) := by
      unfold r prattWalkNext prattLabelMarkovQuantile prattUniformQuantile
      rw [if_pos hq,if_pos (hU 0).2]
    have hK : prattLabelUpwardKernel c q r≠0 := by
      rw [hR]
      exact ne_of_gt (pratt_discrete_quantile_positive_support _ (h₀ q hq) (hS q hq) _ (hU 0))
    have HH := hEdge q hq r hK
    exact ⟨HH.1,HH.2,ih r HH.2 (fun j=>U (j+1)) (fun j=>hU (j+1))⟩

theorem pratt_walk_next_measurable (c : ℕ→ℝ)
    (h₀ : ∀ q,q.Prime→∀ r,0≤prattLabelUpwardKernel c q r)
    (hS : ∀ q,q.Prime→HasSum (prattLabelUpwardKernel c q) 1) (q : ℕ) :
    Measurable (prattWalkNext c q) := by
  by_cases hq : q.Prime
  · have H : prattWalkNext c q = prattLabelMarkovQuantile c q := funext (fun _=>if_pos hq)
    rw [H]
    exact pratt_uniform_quantile_measurable _ (h₀ q hq) (hS q hq)
  · rw [show prattWalkNext c q=(fun _ : ℝ=>(2:ℕ)) from funext (fun _=>if_neg hq)]
    exact measurable_const

theorem pratt_walk_cell_measurable (c : ℕ→ℝ)
    (h₀ : ∀ q,q.Prime→∀ r,0≤prattLabelUpwardKernel c q r)
    (hS : ∀ q,q.Prime→HasSum (prattLabelUpwardKernel c q) 1) (q : ℕ) (w : List ℕ) (j : ℕ) :
    MeasurableSet (prattWalkCell c q w j) := by
  induction w generalizing q j with
  | nil => cases j <;> simp [prattWalkCell]
  | cons r w ih =>
    cases j with
    | zero => exact (pratt_walk_next_measurable c h₀ hS q) (measurableSet_singleton r)
    | succ j => exact ih r j

theorem pratt_walk_word_fiber_measurable (c : ℕ→ℝ)
    (h₀ : ∀ q,q.Prime→∀ r,0≤prattLabelUpwardKernel c q r)
    (hS : ∀ q,q.Prime→HasSum (prattLabelUpwardKernel c q) 1) (n q : ℕ) (w : List ℕ) :
    MeasurableSet {U : ℕ→ℝ | prattWalkWord c n q U=w} := by
  by_cases H : w.length=n
  · rw [←H,pratt_walk_prefix_cylinder]
    exact .pi ((Finset.range _).finite_toSet.countable) (fun i _=>pratt_walk_cell_measurable c h₀ hS q w i)
  · have HH : {U : ℕ→ℝ | prattWalkWord c n q U=w}=∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro U HU
      have HE : prattWalkWord c n q U=w := HU
      exact H (HE ▸ pratt_walk_word_length c n q U)
    rw [HH]
    exact MeasurableSet.empty

theorem pratt_walk_label_measurable (c : ℕ→ℝ)
    (h₀ : ∀ q,q.Prime→∀ r,0≤prattLabelUpwardKernel c q r)
    (hS : ∀ q,q.Prime→HasSum (prattLabelUpwardKernel c q) 1) (n q : ℕ) :
    Measurable (prattWalkLabel c q n) := by
  apply measurable_to_countable'
  intro r
  have H : (prattWalkLabel c q n) ⁻¹' ({r}:Set ℕ)=
      ⋃ w : {v : List ℕ // v.getLastD q=r}, {U : ℕ→ℝ | prattWalkWord c n q U=w.val} := by
    ext U
    simp only [mem_preimage,mem_singleton_iff,mem_iUnion,mem_setOf_eq]
    constructor
    · intro h
      exact ⟨⟨prattWalkWord c n q U,h⟩,rfl⟩
    · rintro ⟨⟨w,hw⟩,H⟩
      unfold prattWalkLabel
      exact H ▸ hw
  rw [H]
  exact MeasurableSet.iUnion (fun w=>pratt_walk_word_fiber_measurable c h₀ hS n q w.val)

#print axioms pratt_walk_prefix_next_cylinder
#print axioms pratt_walk_word_is_up
#print axioms pratt_walk_label_measurable
end
end Pratt
