import Suite.PPTProductZerosRectangularActualNode

namespace LeanSuite.PPTSlot
open Matrix
open LeanSuite.GlueV10 (form)
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 1900000
variable {B : Type} [Fintype B] [LinearOrder B]

def pencilRectangularAnchor : Fin 3→ℂ := Pi.single 0 1

theorem pencil_rectangular_anchor_real (i : Fin 3) :
    star (pencilRectangularAnchor i)=pencilRectangularAnchor i := by
  simp only [pencilRectangularAnchor,Pi.single_apply]
  split_ifs <;> simp

theorem growing_seed_anchor_slice_identity (d : B→ℝ) (Q : B→B→ℝ) (h : ℝ) (s : B→ℝ) :
    mapFromChoi (growingSeedGram d Q h s) (pencilInputProjector pencilRectangularAnchor)=1 := by
  have e : pencilInputProjector pencilRectangularAnchor=Matrix.stdBasisMatrix 0 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pencilInputProjector,pencilRectangularAnchor,Matrix.stdBasisMatrix,Matrix.of_apply]
  rw [e]
  ext a b
  change PPTChoi.choi (mapFromChoi (growingSeedGram d Q h s)) (0,a) (0,b)=_
  rw [choi_mapFromChoi,growingSeedGram_formula]
  simp only [seedColumnBottom,seedColumnTop,Fin.cases_zero,zero_mul,zero_add]
  rw [Finset.sum_eq_single a]
  · by_cases e : a=b <;> simp [e,Matrix.one_apply]
  · intro k _ h; simp [h]
  · simp

theorem pencil_raw_tensor_one (n : ℕ) : pencilRawTensor (1:Matrix B B ℂ) (Fin n)=1 := by
  classical
  ext u v
  change (∏ k : Fin n,(1:Matrix B B ℂ) (u k) (v k))=_
  by_cases h : u=v
  · subst v; simp [Matrix.one_apply]
  · have h' : ∃ k,u k≠v k := by
      by_contra all
      push_neg at all
      exact h (funext all)
    obtain ⟨k,hk⟩ := h'
    rw [Finset.prod_eq_zero (i:=k) (Finset.mem_univ k) (by simp [Matrix.one_apply,hk]),
      Matrix.one_apply,if_neg h]

/-- Nonzero witness at the paper's distinguished e0 for the actual
two-link Choi, with its exact exterior dimension as expectation. -/
theorem pencil_rectangular_anchor_exact_trace {r s : ℕ} (e : Fin r⊕Fin s ≃ B)
    (X : Matrix (Fin 3×B) (Fin 3×B) ℂ)
    (pos : X.PosSemidef) (L : ptLabel X=X) (R : ptWord X=X)
    (anchor : mapFromChoi X (pencilInputProjector pencilRectangularAnchor)=1) :
    let u := prodVec (pencilRectangularNode r pencilRectangularAnchor)
      (pencilRectangularNode s pencilRectangularAnchor)
    form (PPTChoi.choi ((pencilRectangularPsi e X).comp (pencilRectangularPhi r X))) u u =
      (Nat.choose (Fintype.card B) r:ℂ) := by
  classical
  dsimp only
  rw [pencil_rectangular_choi_form_trace e X pos L R _ _
    (pencil_rectangular_node_real r _ pencil_rectangular_anchor_real)]
  simp only [pencil_rectangular_S_on_actual_node,anchor,pencil_raw_tensor_one,Matrix.mul_one,
    pencil_antisym_inclusion_isometry,Matrix.transpose_one,Matrix.one_mul]
  rw [(pencil_complement_hodge_unitary e).2,Matrix.trace_one,pencil_wedge_index_card]

theorem pencil_rectangular_comp_choi_pos {r s : ℕ} (e : Fin r⊕Fin s ≃ B)
    (X : Matrix (Fin 3×B) (Fin 3×B) ℂ)
    (pos : X.PosSemidef) (L : ptLabel X=X) (R : ptWord X=X) :
    (PPTChoi.choi ((pencilRectangularPsi e X).comp (pencilRectangularPhi r X))).PosSemidef := by
  classical
  obtain ⟨P,Q⟩ := pencil_rectangular_both_PPT_links e X pos L R
  rw [entryContract_from_Choi]
  exact entryContract_psd _ _ P.1 Q.1

theorem pencil_rectangular_comp_choi_nonzero {r s : ℕ} (e : Fin r⊕Fin s ≃ B)
    (X : Matrix (Fin 3×B) (Fin 3×B) ℂ)
    (pos : X.PosSemidef) (L : ptLabel X=X) (R : ptWord X=X)
    (anchor : mapFromChoi X (pencilInputProjector pencilRectangularAnchor)=1) :
    PPTChoi.choi ((pencilRectangularPsi e X).comp (pencilRectangularPhi r X))≠0 := by
  intro h
  have E := pencil_rectangular_anchor_exact_trace e X pos L R anchor
  rw [h] at E
  simp only [form,Matrix.zero_mulVec,dotProduct_zero] at E
  have c : r≤Fintype.card B := by
    have he := Fintype.card_congr e
    simp at he
    omega
  exact (by exact_mod_cast (Nat.choose_pos c).ne' : (Nat.choose (Fintype.card B) r:ℂ)≠0) E.symm

theorem pencil_rectangular_true_product_kernel {r s : ℕ} (e : Fin r⊕Fin s ≃ B)
    (X : Matrix (Fin 3×B) (Fin 3×B) ℂ)
    (pos : X.PosSemidef) (L : ptLabel X=X) (R : ptWord X=X)
    (x : Fin 3→ℂ) (y : B→ℂ) (real : ∀ i,star (x i)=x i)
    (yn : y≠0) (ker : X*ᵥprodVec x y=0) :
    PPTChoi.choi ((pencilRectangularPsi e X).comp (pencilRectangularPhi r X)) *ᵥ
      prodVec (pencilRectangularNode r x) (pencilRectangularNode s x)=0 := by
  classical
  let Z := PPTChoi.choi ((pencilRectangularPsi e X).comp (pencilRectangularPhi r X))
  let u := prodVec (pencilRectangularNode r x) (pencilRectangularNode s x)
  have P : Z.PosSemidef := pencil_rectangular_comp_choi_pos e X pos L R
  exact (P.dotProduct_mulVec_zero_iff u).mp
    (pencil_rectangular_form_zero_at_true_node e X pos L R x y real yn ker)

#print axioms growing_seed_anchor_slice_identity
#print axioms pencil_rectangular_anchor_exact_trace
#print axioms pencil_rectangular_comp_choi_nonzero
#print axioms pencil_rectangular_true_product_kernel
end
end LeanSuite.PPTSlot
