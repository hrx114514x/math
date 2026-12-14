import Suite.MatroidV22PrivateNearRainbow

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E G : Type} [Fintype V] [Fintype G] [DecidableEq V] [DecidableEq E]
  [DecidableEq G]

/-- Expose the genuine original heavy families and numeric initial data
for the later prescribed-label insertion theorems. -/
theorem private_near_clique_rounding_data
    (A : G → Finset E) (ed : E → Finset V) (x : E → ℝ) (hx : ∀ a,0≤x a)
    (hMeet : ∀ g a,a∈A g → ∀ b,b∈A g → (ed a∩ed b).Nonempty)
    (d : ℝ) (η : G → ℝ) (hη : ∀ g,0≤η g ∧ η g≤1/100)
    (hK : ∀ g a,a∈A g → ((ed a).card:ℝ)=d+1) (hW : ∀ g,rankLoad x (A g)=d-η g)
    (p : G → V → ℝ) (hP : ∀ g v,p g v=rankLoad x ((A g).filter (fun a => v∈ed a)))
    (hp : ∀ g v,p g v≤1)
    (owner : V → Option G) (hOwn : ∀ g v,owner v=some g ↔ 1/2<p g v)
    (y : V → ℝ) (hyOwn : ∀ g v,owner v=some g → y v=p g v) :
    let gvars (g : G) := (Finset.univ : Finset V).filter (fun v => 1/2<p g v)
    ∃ H : G → Finset E, (∀ g,H g⊆A g) ∧
      (∀ g a,a∈H g → ed a⊆gvars g) ∧
      (∀ g v,rankLoad x ((H g).filter (fun a => v∈ed a))≤1) ∧
      (∀ v,(∑ u : V,(privateActualPairMass H ed x owner v u)^2)≤2) ∧
      (∀ g,rankLoad x (A g)-3*(∑ a∈A g,x a*(∑ v∈ed a,(1-p g v)))≤
        ∑ a∈H g,x a*(∏ v∈ed a,y v)) ∧
      (∀ g,(∑ v∈gvars g,(1-(y v)^2))≤4*(∑ a∈A g,x a*(∑ v∈ed a,(1-p g v)))) := by
  classical
  dsimp only
  let H (g : G) := (A g).filter (fun a => ∀ v∈ed a,1/2<p g v)
  let gvars (g : G) := (Finset.univ : Finset V).filter (fun v => 1/2<p g v)
  let Λ (g : G) := ∑ a∈A g,x a*(∑ v∈ed a,(1-p g v))
  have hOwn' (g : G) (v : V) : v∈gvars g ↔ owner v=some g := by simp [gvars,hOwn]
  have hGroup (g : G) (a : E) (ha : a∈H g) : ed a⊆gvars g := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,(Finset.mem_filter.mp ha).2 v hv⟩
  have hyG (g : G) (v : V) (hv : v∈gvars g) : y v=p g v := hyOwn g v ((hOwn' g v).mp hv)
  have hp0 (g : G) (v : V) : 0≤p g v := by rw [hP]; exact Finset.sum_nonneg (fun a _ => hx a)
  have hLoad (g : G) (v : V) : rankLoad x ((H g).filter (fun a => v∈ed a))≤1 := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) (fun a _ _ => hx a))
    change rankLoad x ((A g).filter (fun a => v∈ed a))≤1
    rw [← hP]
    exact hp g v
  have hBudget (g : G) (a : E) (ha : a∈A g) :
      (∑ b∈A g,x b*max (0:ℝ) (((ed a∩ed b).card:ℝ)-1))≤2 := by
    have h := private_clique_per_label_overlap_budget (A g) ed x a (d+1) (hK g a ha)
      (hMeet g a ha) (fun v => (hP g v).symm ▸ hp g v)
    linarith only [h,hW g,(hη g).2]
  have hSQ (v : V) : (∑ u : V,(privateActualPairMass H ed x owner v u)^2)≤2 := by
    cases hv : owner v with
    | none =>
      have he (u : V) : privateActualPairMass H ed x owner v u=0 := by
        by_cases h : v=u <;> simp [privateActualPairMass,h,hv]
      simp [he]
    | some g =>
      have hEq (u : V) : privateActualPairMass H ed x owner v u =
          if u=v then 0 else rankLoad x (((H g).filter (fun a => v∈ed a)).filter (fun a => u∈ed a)) := by
        by_cases h : u=v
        · simp [privateActualPairMass,h]
        · have hN : v≠u := Ne.symm h
          by_cases ho : owner u=some g
          · rw [if_neg h]
            change (if v=u then 0 else _) = _
            simp only [if_neg hN,hv,if_pos ho]
            congr 1
            ext a; simp only [Finset.mem_filter]; tauto
          · have hEmp : ((H g).filter (fun a => v∈ed a)).filter (fun a => u∈ed a)=∅ := by
              apply Finset.not_nonempty_iff_eq_empty.mp
              rintro ⟨a,ha⟩
              exact ho ((hOwn' g u).mp (hGroup g a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
                (Finset.mem_filter.mp ha).2))
            simp [privateActualPairMass,hN,h,hv,ho,hEmp,rankLoad]
      simp_rw [hEq]
      exact private_overlap_square_from_label_budget (A g) (H g) (Finset.filter_subset _ _) ed x v
        (fun a _ => hx a) 2 (by norm_num) ((hP g v).symm ▸ hp g v) (hBudget g)
  refine ⟨H,fun g => Finset.filter_subset _ _,hGroup,hLoad,hSQ,?_,?_⟩
  · intro g
    have hStart := private_near_heavy_monomial_start (A g) ed x (p g) (fun a _ => hx a)
      (fun v => ⟨hp0 g v,hp g v⟩)
    convert hStart using 1
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    exact Finset.prod_congr rfl (fun v hv => hyG g v (hGroup g a ha hv))
  · intro g
    have hPen := private_heavy_penalty_bound (p g) (fun v => ⟨hp0 g v,hp g v⟩)
    have hEq : (∑ v∈gvars g,(1-(y v)^2))=(∑ v∈gvars g,(1-(p g v)^2)) :=
      Finset.sum_congr rfl (fun v hv => by rw [hyG g v hv])
    rw [hEq,private_heavy_slack_double_count (A g) ed x (p g) (hP g)]
    exact hPen

#print axioms private_near_clique_rounding_data
end
end MatroidBounds
