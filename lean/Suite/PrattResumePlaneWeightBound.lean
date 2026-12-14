import Suite.PrattResumePlaneWeights

open scoped BigOperators
namespace Pratt
noncomputable section
variable {α : Type*} [DecidableEq α]

private theorem compressed_nonnegative (S : Finset α) (K : ℕ → α → α → ℝ)
    (hK : ∀ n q p,0≤K n q p) (f : RunForest) (q : α) :
    0≤prattCompressedMass S K f q := by
  induction f generalizing q with
  | empty => simp [prattCompressedMass]
  | branch d a b ha hb =>
    exact mul_nonneg (Finset.sum_nonneg (fun r _ => mul_nonneg (hK _ _ _) (ha _))) (hb _)

private theorem compressed_bound (S : Finset α) (K : ℕ → α → α → ℝ)
    (C T : ℝ) (hC : 0≤C) (hT : 0≤T)
    (hK : ∀ n q p,0≤K n q p) (hMass : ∀ n q, q∈S → (∑ p∈S,K n q p)≤C^n*T)
    (f : RunForest) (q : α) (hq : q∈S) :
    prattCompressedMass S K f q≤C^f.edges*T^f.segments := by
  induction f generalizing q with
  | empty => simp [prattCompressedMass,RunForest.edges,RunForest.segments]
  | branch d a b ha hb =>
    let A := C^a.edges*T^a.segments
    let B := C^b.edges*T^b.segments
    have hA : 0≤A := by unfold A; positivity
    have hB : 0≤B := by unfold B; positivity
    have hsum : (∑ r∈S,K d q r*prattCompressedMass S K a r)≤C^d*T*A := by
      calc
        _ ≤ ∑ r∈S,K d q r*A := Finset.sum_le_sum
          (fun r hr => mul_le_mul_of_nonneg_left (ha r hr) (hK _ _ _))
        _ = (∑ r∈S,K d q r)*A := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hMass d q hq) hA
    have H : (∑ r∈S,K d q r*prattCompressedMass S K a r)*prattCompressedMass S K b q≤
        (C^d*T*A)*B :=
      mul_le_mul hsum (hb q hq) (compressed_nonnegative S K hK b q) (by positivity)
    exact H.trans_eq (by unfold A B; simp only [RunForest.edges,RunForest.segments,pow_add]; ring)

/-- The exact weight of all decorations of a fixed finite plane shape
    has the manuscript's product upper bound under the uniform
    directed-run moment estimate. The edge labels are dependent on the
    actual endpoint of each earlier run. -/
theorem pratt_plane_weight_le (S : Finset α) (W : α → α → ℝ)
    (C T : ℝ) (hC : 0≤C) (hT : 1≤T)
    (hW : ∀ q p,0≤W q p)
    (hMass : ∀ n q, q∈S → (∑ p∈S,prattSingleEdgePath S W n q p)≤C^n*T)
    (f : PlaneForest) (q : α) (hq : q∈S) :
    prattUncompressedMass S W f q≤C^f.nodes*T^(2*f.leaves) := by
  have hK (n : ℕ) (q p : α) : 0≤prattSingleEdgePath S W n q p := by
    induction n generalizing q with
    | zero => by_cases h : q=p <;> simp [prattSingleEdgePath,h]
    | succ n ih => exact Finset.sum_nonneg (fun r _=>mul_nonneg (hW _ _) (ih r))
  rw [← pratt_plane_compression_preserves_weights]
  have H := compressed_bound S (prattSingleEdgePath S W) C T hC (by linarith) hK hMass f.compress q hq
  rw [f.compress_edges] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hT (pratt_plane_maximal_run_compression f).2) (by positivity))

#print axioms pratt_plane_weight_le
end
end Pratt
