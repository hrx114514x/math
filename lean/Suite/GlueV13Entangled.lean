import Suite.GlueV11Actual

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "I" => Coord A₁ A₂ B₁ B₂
local notation "A" => Part A₁ A₂
local notation "B" => Part B₁ B₂
local notation "M₀" => M A₁ A₂ B₁ B₂

theorem projector_psd (v : I → ℂ) : (projector v).PosSemidef := by
  let V : Matrix I Unit ℂ := fun i _ => v i
  have h : projector v = V*Vᴴ := by
    ext i j
    simp [V,projector,Matrix.mul_apply]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem aft_sum_matrix {D : Type} (s : Finset D) (f : D → M₀) :
    aft (∑ j ∈ s, f j) = ∑ j ∈ s, aft (f j) := by
  ext i k
  simp [aft,Matrix.sum_apply]

theorem psd_sum_matrix {D : Type} (s : Finset D) (f : D → M₀)
    (h : ∀ j ∈ s, (f j).PosSemidef) : (∑ j ∈ s, f j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : M₀).PosSemidef)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

/-- A rank>1 complex PPT extreme ray is not a finite positive
product-projector sum. Nonnegative coefficients can be absorbed into the
first factor, so this excludes the ordinary separable cone. -/
theorem extreme_rank_above_one_entangled {X : M₀} (hX : coneExtreme X) (hr : 1 < X.rank) :
    ¬ ∃ (n : ℕ) (a : Fin n → A → ℂ) (b : Fin n → B → ℂ),
      X = ∑ j, projector (prodv (a j) (b j)) := by
  classical
  rintro ⟨n,a,b,h⟩
  let P (j : Fin n) := projector (prodv (a j) (b j))
  have he : ∃ j : Fin n, P j ≠ 0 := by
    by_contra! h0
    have X0 : X=0 := by
      rw [h]
      change (∑ j, P j) = 0
      simp [h0]
    rw [X0,Matrix.rank_zero] at hr
    omega
  obtain ⟨j,hj⟩ := he
  let Y := ∑ i ∈ Finset.univ.erase j, P i
  have e : P j + Y = X := by
    have t := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) P (Finset.mem_univ j)
    rw [h]
    exact t
  have pp (i : Fin n) : (P i).PosSemidef := projector_psd _
  have pt (i : Fin n) : (aft (P i)).PosSemidef := by
    dsimp only [P]
    rw [projector_pt_product]
    exact projector_psd _
  have yP : Y.PosSemidef := psd_sum_matrix _ _ (fun _ _ => pp _)
  have yT : (aft Y).PosSemidef := by
    dsimp only [Y]
    rw [aft_sum_matrix]
    exact psd_sum_matrix _ _ (fun _ _ => pt _)
  obtain ⟨r,_,he⟩ := hX _ _ e (pp _) yP (pt _) yT
  have nr : (r:ℂ) ≠ 0 := by intro h; rw [h,zero_smul] at he; exact hj he
  have low := projector_rank_le_one (prodv (a j) (b j))
  change (P j).rank ≤ 1 at low
  rw [he,rank_smul_ne_zero nr] at low
  omega

#print axioms extreme_rank_above_one_entangled
end LeanSuite.GlueV10
