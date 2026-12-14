import Suite.PPTV15BistochFinish

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (H : I→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "K" => (Σ i,H i)
local notation "M" => Matrix K K ℂ
local notation "C" => Matrix (K×K) (K×K) ℂ

def assembledBlockLinearMap
    (G : ∀ i j, Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ) : M→ₗ[ℂ]M where
  toFun := assembledBlockChannel H G
  map_add' X Y := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases e : i=j
    · subst j
      simp only [assembledBlockChannel,Matrix.of_apply,dif_pos rfl,Matrix.add_apply]
      have h (k : I) : diagonalMatrixBlock H (X+Y) k =
          diagonalMatrixBlock H X k+diagonalMatrixBlock H Y k := rfl
      simp only [h,map_add,Finset.sum_add_distrib,Matrix.add_apply,dif_pos trivial]
    · simp [assembledBlockChannel,e]
  map_smul' c X := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases e : i=j
    · subst j
      simp only [assembledBlockChannel,Matrix.of_apply,dif_pos rfl,Matrix.smul_apply,RingHom.id_apply]
      have h (k : I) : diagonalMatrixBlock H (c•X) k =
          c•diagonalMatrixBlock H X k := rfl
      simp only [h,map_smul,← Finset.smul_sum,dif_pos trivial,Matrix.smul_apply]
    · simp [assembledBlockChannel,e]

def pairBlockEmbed (i j : I) : (H i×H j)→(K×K) :=
  fun p => (⟨i,p.1⟩,⟨j,p.2⟩)

def pairBlockLift (i j : I)
    (A : Matrix (H i×H j) (H i×H j) ℂ) : C :=
  let E := LeanSuite.GlueV10.coordinateSlice (pairBlockEmbed H i j)
  E*A*Eᴴ

theorem pairBlockLift_psd (i j : I) (A : Matrix (H i×H j) (H i×H j) ℂ) (hA : A.PosSemidef) :
    (pairBlockLift H i j A).PosSemidef :=
  hA.mul_mul_conjTranspose_same _

theorem coordinateLift_entry_on {V W : Type} [Fintype W] [DecidableEq V]
    (f : W→V) (hf : Function.Injective f) (A : Matrix W W ℂ) (i j : W) :
    (LeanSuite.GlueV10.coordinateSlice f*A*(LeanSuite.GlueV10.coordinateSlice f)ᴴ) (f i) (f j)=A i j := by
  classical
  simp only [LeanSuite.GlueV10.coordinateSlice,Matrix.mul_apply,Matrix.submatrix_apply,Matrix.conjTranspose_apply,
    id_eq,Matrix.one_apply,hf.eq_iff]
  rw [Finset.sum_eq_single j]
  · simp only [if_true,star_one,mul_one]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ h; simp [Ne.symm h]
    · simp
  · intro j' _ h; simp [Ne.symm h]
  · simp

theorem coordinateLift_entry_off {V W : Type} [Fintype W] [DecidableEq V]
    (f : W→V) (A : Matrix W W ℂ) (i j : V) (h : i∉Set.range f ∨ j∉Set.range f) :
    (LeanSuite.GlueV10.coordinateSlice f*A*(LeanSuite.GlueV10.coordinateSlice f)ᴴ) i j=0 := by
  classical
  simp only [LeanSuite.GlueV10.coordinateSlice,Matrix.mul_apply,Matrix.submatrix_apply,Matrix.conjTranspose_apply,
    id_eq,Matrix.one_apply]
  rcases h with hi|hj
  · have e (u : W) : i≠f u := fun he => hi ⟨u,he.symm⟩
    simp [e]
  · have e (u : W) : j≠f u := fun he => hj ⟨u,he.symm⟩
    simp [e]

theorem pairBlockEmbed_injective (i j : I) : Function.Injective (pairBlockEmbed H i j) := by
  intro a b e
  have ea := congrArg Prod.fst e
  have eb := congrArg Prod.snd e
  exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp ea).2) (eq_of_heq (Sigma.mk.inj_iff.mp eb).2)

theorem pairBlockLift_entry_on (i j : I)
    (A : Matrix (H i×H j) (H i×H j) ℂ) (p q : H i×H j) :
    pairBlockLift H i j A (pairBlockEmbed H i j p) (pairBlockEmbed H i j q)=A p q :=
  coordinateLift_entry_on _ (pairBlockEmbed_injective H i j) A p q

theorem pairBlockLift_entry_off (i j : I)
    (A : Matrix (H i×H j) (H i×H j) ℂ) (p q : K×K)
    (h : p∉Set.range (pairBlockEmbed H i j) ∨ q∉Set.range (pairBlockEmbed H i j)) :
    pairBlockLift H i j A p q=0 :=
  coordinateLift_entry_off _ A p q h

#print axioms pairBlockLift_entry_on
#print axioms pairBlockLift_entry_off
end
end LeanSuite.PPTSlot
