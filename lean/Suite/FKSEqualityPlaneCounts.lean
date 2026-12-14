import Suite.FKSEqualityUniformMass

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sum_overlap_cards_by_points (ed : E → Finset V) (e : E) :
    (∑ f, (ed e ∩ ed f).card) = ∑ v ∈ ed e, (vertexRow ed v).card := by
  classical
  calc
    _ = ∑ f : E, ∑ v ∈ ed e, if v ∈ ed f then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter]
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp [vertexRow]

/-- Counting all matches with one line gives exactly the extremal number
k(k−1)+1 of lines, and distinct lines meet in precisely one actual point. -/
theorem regular_uniform_plane_line_count (ed : E → Finset V) (x : E → ℝ) (k : ℕ)
    (hk : 2 ≤ k) (hEd : ∀ e, (ed e).card=k) (hcl : ∀ e f, (ed e ∩ ed f).Nonempty)
    (hx : ∀ e, x e=1/(k:ℝ)) (hbig : (k:ℝ)-1 < ∑ e,x e)
    (hdeg : ∀ v, (vertexRow ed v).Nonempty → (vertexRow ed v).card=k) :
    Fintype.card E = k*(k-1)+1 ∧ ∀ e f, e ≠ f → (ed e ∩ ed f).card = 1 := by
  classical
  have hkR : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hX : (∑ e,x e) = (Fintype.card E:ℝ)/(k:ℝ) := by
    simp [hx,nsmul_eq_mul,div_eq_mul_inv]
  rw [hX] at hbig
  have hlarge := (lt_div_iff₀ hkR).mp hbig
  have hlarge' : k*(k-1) < Fintype.card E := by
    exact_mod_cast (show ((k*(k-1):ℕ):ℝ) < Fintype.card E from by
      rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,mul_comm]
      exact hlarge)
  have hE : Nonempty E := Fintype.card_pos_iff.mp (by omega)
  let point (e f : E) := (ed e ∩ ed f).card
  let approx (e f : E) := if f=e then k else 1
  have Hconst (e : E) : (∑ f, point e f) = k*k := by
    unfold point
    rw [sum_overlap_cards_by_points]
    calc
      _ = ∑ _v ∈ ed e, k := by
        apply Finset.sum_congr rfl
        intro v hv
        exact hdeg v ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
      _ = _ := by simp [hEd]
  have Happ (e : E) : (∑ f, approx e f) = Fintype.card E + (k-1) := by
    have H (f : E) : approx e f = 1 + if f=e then k-1 else 0 := by
      unfold approx
      split <;> omega
    simp_rw [H,Finset.sum_add_distrib]
    simp
  have hbound (e f : E) : approx e f ≤ point e f := by
    by_cases h : f=e
    · subst f
      simp [approx,point,hEd]
    · dsimp only [approx]
      rw [if_neg h]
      exact Finset.card_pos.mpr (hcl e f)
  have hceil : Fintype.card E ≤ k*(k-1)+1 := by
    obtain ⟨e⟩ := hE
    have H := Finset.sum_le_sum (s:=(Finset.univ : Finset E)) (fun f _ => hbound e f)
    rw [Happ,Hconst] at H
    have Hk : k*k = k*(k-1)+k := by
      have hm : k = (k-1)+1 := by omega
      calc k*k = k*((k-1)+1) := congrArg (fun n => k*n) hm
           _ = _ := by ring
    omega
  have hn : Fintype.card E = k*(k-1)+1 := by omega
  refine ⟨hn,fun e f hef => ?_⟩
  have hmin : 1 ≤ point e f := Finset.card_pos.mpr (hcl e f)
  apply le_antisymm _ hmin
  by_contra Hbig
  have HH : approx e f < point e f := by
    dsimp only [approx]
    rw [if_neg (Ne.symm hef)]
    exact lt_of_not_ge Hbig
  have H := Finset.sum_lt_sum (s:=(Finset.univ : Finset E)) (fun f _ => hbound e f)
    ⟨f,Finset.mem_univ _,HH⟩
  rw [Happ,Hconst,hn] at H
  have Hk : k*k = k*(k-1)+k := by
    have hm : k = (k-1)+1 := by omega
    calc k*k = k*((k-1)+1) := congrArg (fun n => k*n) hm
         _ = _ := by ring
  omega

#print axioms sum_overlap_cards_by_points
#print axioms regular_uniform_plane_line_count
end
end FKS
