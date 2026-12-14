import Suite.MatroidV10PrivateDirectionCombination
import Suite.MatroidV10PrivateBoundaryMove
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {D V G E I C : Type} [Fintype D] [Fintype G] [Fintype I]
  [DecidableEq D] [DecidableEq G] [DecidableEq V] [DecidableEq I]

/-- The actual simultaneous local move in private_slots §1 after a
conflict-free supply of tangent directions has been selected. Includes
both zero and minimal nonzero derivative-column cases. -/
theorem private_local_boundary_move_from_directions
    (row : I → (V → ℝ) →ₗ[ℝ] ℝ) (bound : I → ℝ)
    (y : V → ℝ) (hy : ∀ i,row i y≤bound i)
    (hBox : ∀ x, (∀ i,row i x≤bound i) → ∀ v,0≤x v ∧ x v≤1)
    (hBounded : ∀ z : V → ℝ,z≠0 → ∃ i,0<row i z)
    (A : G → Finset E) (vars : E → Finset V) (w : E → ℝ)
    (gvars : G → Finset V) (owner : V → Option G)
    (hOwn : ∀ g v,v∈gvars g ↔ owner v=some g)
    (hG : ∀ g a,a∈A g → vars a⊆gvars g)
    (hw : ∀ g a,a∈A g → 0≤w a)
    (color : V → C) (hColor : ∀ g a,a∈A g → Set.InjOn color (↑(vars a) : Set V))
    (ε : ℝ) (hε : 0<ε)
    (S : D → Finset V) (hS : ∀ d,(S d).Nonempty ∧ (S d).card≤2)
    (hDis : Set.PairwiseDisjoint (Set.univ : Set D) S)
    (dir : D → V → ℝ) (hDir : ∀ d v,v∈S d ↔ dir d v≠0)
    (hLive : ∀ d v,v∈S d → 0<y v ∧ y v<1)
    (hTang : ∀ d i,row i y=bound i → row i (dir d)=0)
    (hMonoColor : ∀ d u v,u∈S d → v∈S d → color u=color v)
    (hSmallPair : ∀ d e,d≠e → ∀ u∈S d,∀ v∈S e,∀ g,
      rankLoad w ((A g).filter (fun a => u∈vars a ∧ v∈vars a))≤ε)
    (hDim : Fintype.card G<Fintype.card D) :
    ∃ Y : V → ℝ,
      (∀ i,row i Y≤bound i) ∧
      ((Finset.univ : Finset I).filter (fun i => row i y=bound i)) ⊂
        ((Finset.univ : Finset I).filter (fun i => row i Y=bound i)) ∧
      (∀ v,(y v=0 ∨ y v=1) → Y v=y v) ∧
      ∀ g,privateGroupPotential (A g) vars w (gvars g) ε y (fun _ => 0) 0≤
        privateGroupPotential (A g) vars w (gvars g) ε Y (fun _ => 0) 0 := by
  classical
  let grad (g : G) := privateGroupGradient (A g) vars w ε y
  let b (d : D) (v : V) := match owner v with
    | some g => grad g v*dir d v
    | none => dir d v
  have hb (d : D) (v : V) (hv : v∈S d) : b d v≠0 := by
    have hne := (hDir d v).mp hv
    unfold b
    split
    · rename_i g hg
      exact mul_ne_zero (private_group_gradient_positive (A g) vars w ε hε y
        (fun e => (hBox y hy e).1) (hw g) v (hLive d v hv).1).ne' hne
    · exact hne
  obtain ⟨f,hf,hEq,hFour⟩ :=
    private_derivative_four_moves S (fun d => (hS d).2) hDis owner b hb hDim
  let z (v : V) := ∑ d : D,f d*dir d v
  have hZ := private_sum_direction_nonzero S (fun d => (hS d).1) hDis dir hDir f hf
  have hSupp (v : V) (hv : z v≠0) : ∃ d,f d≠0 ∧ v∈S d := hZ.2 v hv
  have hTan (i : I) (hi : row i y=bound i) : row i z=0 := by
    have hZeq : z=∑ d : D,f d • dir d := by
      funext v
      simp [z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [hZeq,map_sum]
    simp [hTang,hi]
  obtain ⟨t,ht,hFeas,hNew⟩ := private_finite_linear_boundary_move row bound y z hy hTan
    (hBounded z hZ.1)
  let Y := y+t•z
  have hY : ∀ i,row i Y≤bound i := hFeas t ht.le le_rfl
  refine ⟨Y,hY,hNew,?_,?_⟩
  · intro v hv
    have hz : z v=0 := by
      apply Classical.byContradiction
      intro h
      obtain ⟨d,hd,hm⟩ := hSupp v h
      have hh := hLive d v hm
      rcases hv with h0|h1 <;> simp_all
    simp [Y,hz]
  · intro g
    let M := (((Finset.univ : Finset D).filter (fun d => f d≠0)).biUnion S).filter
      (fun v => owner v=some g)
    have hMG : M⊆gvars g := fun v hv => (hOwn g v).mpr (Finset.mem_filter.mp hv).2
    have hMiss (v : V) (hv : v∈gvars g) (hm : v∉M) : z v=0 := by
      apply Classical.byContradiction
      intro h
      obtain ⟨d,hd,hs⟩ := hSupp v h
      exact hm (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ d,hd⟩,hs⟩,(hOwn g v).mp hv⟩)
    have hPair (u : V) (hu : u∈M) (v : V) (hv : v∈M) (hne : v≠u) :
        rankLoad w ((A g).filter (fun a => u∈vars a ∧ v∈vars a))≤ε := by
      obtain ⟨d,hd,hdu⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hu).1
      obtain ⟨e,he,hev⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hv).1
      by_cases h : d=e
      · subst e
        rw [private_monomial_same_color_zero (A g) vars color (hColor g) u v hne.symm
          (hMonoColor d u v hdu hev)]
        simpa [rankLoad] using hε.le
      · exact hSmallPair d e h u hdu v hev g
    have hDeriv : privateGroupPotentialDeriv (A g) vars w (gvars g) ε y z 0=0 := by
      rw [private_group_gradient_derivative (A g) vars w (gvars g) (hG g)]
      change (∑ v ∈ gvars g,grad g v*(∑ d : D,f d*dir d v))=0
      rw [private_sum_direction_derivative S dir
        (fun d v h => Classical.byContradiction (fun h' => h ((hDir d v).mpr h'))) owner gvars hOwn grad f g]
      have hh := hEq g
      convert hh using 1
      apply Finset.sum_congr rfl
      intro d _
      congr 1
      apply Finset.sum_congr rfl
      intro v hv
      simp [b,(Finset.mem_filter.mp hv).2]
    have hBoxLine (s : ℝ) (hs : s∈Set.Icc (0:ℝ) t) (v : V) :
        0≤y v+s*z v ∧ y v+s*z v≤1 :=
      hBox (y+s•z) (hFeas s hs.1 hs.2) v
    have hh := private_actual_group_potential_preserved (A g) vars w (gvars g) M hMG
      (hG g) (hw g) ε t hε.le ht.le (hFour g) y z hMiss hBoxLine hPair hDeriv
    simpa [privateGroupPotential,privateAffineProduct,Y,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using hh

#print axioms private_local_boundary_move_from_directions
end
end MatroidBounds
