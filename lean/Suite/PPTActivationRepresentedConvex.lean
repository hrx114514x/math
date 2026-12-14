import Suite.PPTActivationActualRepresentedSeed
namespace PPTActivationRepresented
open LeanSuite.PPTSlot
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2700000

def orthogonalInputFlags {D E A : Type}
    (F : Matrix (D×A) (D×A) ℂ) (G : Matrix (E×A) (E×A) ℂ) :
    Matrix ((D⊕E)×A) ((D⊕E)×A) ℂ :=
  (Matrix.fromBlocks F 0 0 G).submatrix (Equiv.sumProdDistrib D E A) (Equiv.sumProdDistrib D E A)

theorem flags_pos {D E A : Type} [Fintype D] [Fintype E] [Fintype A]
    [DecidableEq D] [DecidableEq E] [DecidableEq A]
    (F : Matrix (D×A) (D×A) ℂ) (G : Matrix (E×A) (E×A) ℂ)
    (p : F.PosSemidef) (q : G.PosSemidef) :
    (orthogonalInputFlags F G).PosSemidef := by
  obtain ⟨J,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp p
  obtain ⟨K,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp q
  have h := Matrix.posSemidef_conjTranspose_mul_self (Matrix.fromBlocks J 0 0 K)
  apply Matrix.PosSemidef.submatrix _ (Equiv.sumProdDistrib D E A)
  simpa only [Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero] using h

theorem flags_ptWord {D E A : Type}
    (F : Matrix (D×A) (D×A) ℂ) (G : Matrix (E×A) (E×A) ℂ) :
    ptWord (orthogonalInputFlags F G)=orthogonalInputFlags (ptWord F) (ptWord G) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;> rfl

theorem flags_PPT {D E A : Type} [Fintype D] [Fintype E] [Fintype A]
    [DecidableEq D] [DecidableEq E] [DecidableEq A]
    (F : Matrix (D×A) (D×A) ℂ) (G : Matrix (E×A) (E×A) ℂ)
    (p : PPTChoiPositive F) (q : PPTChoiPositive G) :
    PPTChoiPositive (orthogonalInputFlags F G) :=
  ⟨flags_pos _ _ p.1 q.1,by rw [flags_ptWord]; exact flags_pos _ _ p.2 q.2⟩

def coherentFlaggedVector {D E S T : Type} (v : D×S→ℂ) (w : E×T→ℂ) (p : ℝ) :
    ((D⊕E)×(S⊕T))→ℂ := fun i => match i.1,i.2 with
  | .inl d,.inl s => (Real.sqrt p:ℂ)*v (d,s)
  | .inr e,.inr t => (Real.sqrt (1-p):ℂ)*w (e,t)
  | _,_ => 0

theorem orthogonal_flags_kill_coherent_cross_terms
    {D E S T A B : Type}
    [Fintype D] [Fintype E] [Fintype S] [Fintype T]
    [DecidableEq D] [DecidableEq E] [DecidableEq S] [DecidableEq T]
    (F : Matrix (D×A) (D×A) ℂ) (F' : Matrix (E×A) (E×A) ℂ)
    (G : Matrix (S×B) (S×B) ℂ) (G' : Matrix (T×B) (T×B) ℂ)
    (v : D×S→ℂ) (w : E×T→ℂ) (p : ℝ) (p0 : 0≤p) (p1 : p≤1) :
    let u := coherentFlaggedVector v w p
    mapFromChoi (jointLocalChoi (orthogonalInputFlags F F') (orthogonalInputFlags G G')) (pairOuter u u)=
      (p:ℂ)•mapFromChoi (jointLocalChoi F G) (pairOuter v v) +
      ((1-p:ℝ):ℂ)•mapFromChoi (jointLocalChoi F' G') (pairOuter w w) := by
  dsimp only
  ext i j
  have a (z w : ℂ) : (((Real.sqrt p:ℝ):ℂ)*z)*star (((Real.sqrt p:ℝ):ℂ)*w) =
      (p:ℂ)*(z*star w) := by
    rw [star_mul',Complex.star_def,Complex.conj_ofReal]
    have s : ((Real.sqrt p:ℂ)*(Real.sqrt p:ℂ))=p := by rw [←Complex.ofReal_mul,Real.mul_self_sqrt p0]
    rw [←s]
    ring
  have b (z w : ℂ) : (((Real.sqrt (1-p):ℝ):ℂ)*z)*star (((Real.sqrt (1-p):ℝ):ℂ)*w) =
      ((1-p:ℝ):ℂ)*(z*star w) := by
    rw [star_mul',Complex.star_def,Complex.conj_ofReal]
    have s : ((Real.sqrt (1-p):ℂ)*(Real.sqrt (1-p):ℂ))=((1-p:ℝ):ℂ) := by
      rw [←Complex.ofReal_mul,Real.mul_self_sqrt (sub_nonneg.mpr p1)]
    rw [←s]
    ring
  simp only [mapFromChoi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,jointLocalChoi,orthogonalInputFlags,Matrix.submatrix_apply,Fintype.sum_prod_type,
    Fintype.sum_sum_type,coherentFlaggedVector,pairOuter,Equiv.sumProdDistrib_apply_left,
    Equiv.sumProdDistrib_apply_right,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,a,b,star_zero,
    mul_zero,zero_mul,Finset.sum_const_zero,add_zero,zero_add,←Finset.mul_sum,mul_assoc]

#print axioms orthogonal_flags_kill_coherent_cross_terms
#print axioms flags_PPT
end
end PPTActivationRepresented
