import Suite.PPTProductZerosComplementHodge

namespace LeanSuite.PPTSlot
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {B : Type} [Fintype B] [LinearOrder B]
variable {r s : ℕ}

def pencilPermSign {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ):ℂ)

theorem pencil_volume_permuted_tuples (e : Fin r⊕Fin s ≃ B)
    (u : Fin r→B) (v : Fin s→B) (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin s)) :
    pencilTensorVolume e (u∘σ) (v∘τ) =
      (pencilPermSign σ*pencilPermSign τ)*pencilTensorVolume e u v := by
  let π := e.permCongr (Equiv.sumCongr σ τ)
  have eq : pencilJoinTensorLabels e (u∘σ,v∘τ) = pencilJoinTensorLabels e (u,v) ∘ π := by
    funext x
    obtain ⟨a,rfl⟩ := e.surjective x
    cases a <;> simp [π,pencilJoinTensorLabels,Equiv.arrowCongr]
  unfold pencilTensorVolume
  simp only [Matrix.of_apply,eq]
  change ((1:Matrix B B ℂ).submatrix id (pencilJoinTensorLabels e (u,v) ∘ π)).det = _
  have eq' : ((1:Matrix B B ℂ).submatrix id (pencilJoinTensorLabels e (u,v) ∘ π)) =
      (((1:Matrix B B ℂ).submatrix id (pencilJoinTensorLabels e (u,v))).submatrix id π) := rfl
  rw [eq',Matrix.det_permute']
  simp only [π,Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr,pencilPermSign,
    Units.val_mul,Int.cast_mul]

theorem pencil_weight_times_sign {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    pencilWedgeWeight σ*pencilPermSign σ=((Real.sqrt (n.factorial:ℝ):ℝ):ℂ)⁻¹ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
  · simp [pencilWedgeWeight,pencilPermSign,h,div_eq_mul_inv]
  · simp [pencilWedgeWeight,pencilPermSign,h,neg_div,one_div]

theorem pencil_sum_weight_times_sign (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), pencilWedgeWeight σ*pencilPermSign σ) =
      ((Real.sqrt (n.factorial:ℝ):ℝ):ℂ) := by
  simp only [pencil_weight_times_sign,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin]
  have h : ((Real.sqrt (n.factorial:ℝ):ℝ):ℂ)^2=(n.factorial:ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  have p : (0:ℝ)<Real.sqrt (n.factorial:ℝ) := by positivity
  have hn : ((Real.sqrt (n.factorial:ℝ):ℝ):ℂ)≠0 := by exact_mod_cast (ne_of_gt p)
  rw [←h,pow_two,mul_assoc,mul_inv_cancel₀ hn,mul_one]

private theorem pencil_picker_volume_entry (e : Fin r⊕Fin s ≃ B)
    (p : PencilWedgeIndex B r × Equiv.Perm (Fin r))
    (q : PencilWedgeIndex B s × Equiv.Perm (Fin s)) :
    ((pencilTuplePicker B r)ᵀ*pencilTensorVolume e*pencilTuplePicker B s) p q =
      pencilTensorVolume e (pencilWedgeTuple p) (pencilWedgeTuple q) := by
  classical
  have H (v : Fin s→B) :
      (∑ u : Fin r→B, (if u=pencilWedgeTuple p then (1:ℂ) else 0)*pencilTensorVolume e u v) =
        pencilTensorVolume e (pencilWedgeTuple p) v := by
    rw [Finset.sum_eq_single (pencilWedgeTuple p)]
    · simp
    · intro u _ h; simp [h]
    · simp
  simp only [Matrix.mul_apply,Matrix.transpose_apply,pencilTuplePicker,Matrix.of_apply]
  simp_rw [H]
  rw [Finset.sum_eq_single (pencilWedgeTuple q)]
  · simp
  · intro v _ h; simp [h]
  · simp

private theorem pencil_sign_left {T : Type}
    (M : Matrix (PencilWedgeIndex B r × Equiv.Perm (Fin r)) T ℂ)
    (i : PencilWedgeIndex B r) (j : T) :
    ((pencilTupleSignMatrix B r)ᵀ*M) i j =
      ∑ σ, pencilWedgeWeight σ * M (i,σ) j := by
  classical
  simp only [Matrix.mul_apply,Matrix.transpose_apply,pencilTupleSignMatrix,Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro S _ h; simp [h]
  · simp

private theorem pencil_sign_right {T : Type}
    (M : Matrix T (PencilWedgeIndex B s × Equiv.Perm (Fin s)) ℂ)
    (i : T) (j : PencilWedgeIndex B s) :
    (M*pencilTupleSignMatrix B s) i j =
      ∑ τ, M i (j,τ) * pencilWedgeWeight τ := by
  classical
  simp only [Matrix.mul_apply,pencilTupleSignMatrix,Matrix.of_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro S _ h; simp [h]
  · simp

/-- Exact normalized tensor-volume sandwich, including the two
normalizing factorials. This is the Hodge matrix from ascending basis
columns, not an arbitrary pairing. -/
theorem pencil_normalized_antisym_volume_sandwich (e : Fin r⊕Fin s ≃ B) :
    (pencilAntisymInclusion B r)ᵀ*pencilTensorVolume e*pencilAntisymInclusion B s =
      (((Real.sqrt (r.factorial:ℝ):ℝ):ℂ)*((Real.sqrt (s.factorial:ℝ):ℝ):ℂ)) •
        pencilComplementHodge e := by
  classical
  unfold pencilAntisymInclusion
  rw [Matrix.transpose_mul]
  let N := (pencilTuplePicker B r)ᵀ*pencilTensorVolume e*pencilTuplePicker B s
  have assoc : ((pencilTupleSignMatrix B r)ᵀ*(pencilTuplePicker B r)ᵀ)*
      pencilTensorVolume e*(pencilTuplePicker B s*pencilTupleSignMatrix B s) =
      ((pencilTupleSignMatrix B r)ᵀ*N)*pencilTupleSignMatrix B s := by
    simp only [N,Matrix.mul_assoc]
  rw [assoc]
  ext S T
  rw [pencil_sign_right]
  simp_rw [pencil_sign_left]
  have Nval (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin s)) :
      N (S,σ) (T,τ) = (pencilPermSign σ*pencilPermSign τ)*pencilComplementHodge e S T := by
    rw [show N (S,σ) (T,τ)=pencilTensorVolume e
      (pencilWedgeTuple (S,σ)) (pencilWedgeTuple (T,τ)) from pencil_picker_volume_entry e _ _]
    change pencilTensorVolume e (pencilWedgeSorted S ∘ σ) (pencilWedgeSorted T ∘ τ) = _
    rw [pencil_volume_permuted_tuples,←pencil_complement_hodge_eq_sorted_volume]
  simp_rw [Nval]
  simp only [Matrix.smul_apply,smul_eq_mul]
  calc
    _ = (∑ σ, pencilWedgeWeight σ*pencilPermSign σ) *
        (∑ τ, pencilWedgeWeight τ*pencilPermSign τ) * pencilComplementHodge e S T := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro τ _
      ring
    _ = _ := by rw [pencil_sum_weight_times_sign,pencil_sum_weight_times_sign]; ring

#print axioms pencil_normalized_antisym_volume_sandwich
end
end LeanSuite.PPTSlot
