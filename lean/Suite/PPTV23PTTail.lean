import Suite.PPTV23PoissonObservables
import Suite.PPTV23ClockPPTMargin
import Suite.PPTV15SupportedTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
variable {K : Type} [Fintype K] [DecidableEq K]
local notation "M" => Matrix K K ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi
local notation "C" => Matrix (K×K) (K×K) ℂ
local notation "d" => (Fintype.card K:ℝ)

def wordVarianceTranspose : C→ₗ[ℂ]C where
  toFun := ptWord
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem choi_trace_tp_actual (G : E) (tp : ∀ X,(G X).trace=X.trace) : (J G).trace=(Fintype.card K:ℂ) := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,PPTChoi.choi,Matrix.of_apply]
  change (∑ i,(G (Matrix.stdBasisMatrix i i 1)).trace)=_
  simp_rw [tp]
  simp

theorem wordHerm_preserved (X : C) (h : X.IsHermitian) : (ptWord X).IsHermitian := by
  ext p q
  change star (X (q.1,p.2) (p.1,q.2))=X (p.1,q.2) (q.1,p.2)
  exact congrFun (congrFun h (p.1,q.2)) (q.1,p.2)

theorem wordEntry_mass_le (X : C) (p : X.PosSemidef) (h : X.trace.re=d) :
    entryMass (ptWord X)≤d^5 := by
  unfold entryMass
  calc
    _ ≤ ∑ _ : K×K,∑ _ : K×K,d := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      change ‖X (i.1,j.2) (j.1,i.2)‖≤d
      rw [← h]
      exact psd_entry_le_trace X p _ _
    _ = _ := by simp [Fintype.card_prod]; ring

theorem pt_lower_uniform (G : E) (g : (J G).PosSemidef) (tp : ∀ X,(G X).trace=X.trace) :
    ((d^5:ℝ)•(1:C)+ptWord (J G)).PosSemidef := by
  have h : entryMass (-(ptWord (J G)))≤d^5 := by
    unfold entryMass
    simp only [Matrix.neg_apply,norm_neg]
    apply wordEntry_mass_le _ g
    rw [choi_trace_tp_actual G tp,Complex.natCast_re]
  have hP : (1:C).IsHermitian := Matrix.isHermitian_one
  have e := real_smul_proj_dominates (1:C) (-(ptWord (J G))) hP (by simp)
    ((wordHerm_preserved _ g.isHermitian).neg) (by simp) _ h
  simpa only [sub_neg_eq_add,← Complex.real_smul] using e

theorem ppt_tail_decompose (G : E) (t : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => poissonWeight t (n+k)•ptWord (J (mapPower0 G (n+k))))
      (ptWord (J (poissonMap G t))-
        ∑ i∈Finset.range k,poissonWeight t i•ptWord (J (mapPower0 G i))) := by
  have F := poissonMap_choi_HasSum G t
  let L := (wordVarianceTranspose : C→ₗ[ℂ]C).restrictScalars ℝ
  have con : Continuous (L:C→C) := LinearMap.continuous_of_finiteDimensional _
  have Z := F.map L con
  have eqs : ∀ j, L (poissonWeight t j•J (mapPower0 G j))=
      poissonWeight t j•ptWord (J (mapPower0 G j)) := fun j => L.map_smul _ _
  change HasSum (fun n => L (poissonWeight t n•J (mapPower0 G n))) (ptWord (J (poissonMap G t))) at Z
  simp only [eqs] at Z
  let f (n : ℕ) := poissonWeight t n • ptWord (J (mapPower0 G n))
  change HasSum (fun n => f (n+k)) (ptWord (J (poissonMap G t))-∑ i∈Finset.range k,f i)
  apply (hasSum_nat_add_iff (f := f) k).mpr
  rwa [sub_add_cancel]

#print axioms pt_lower_uniform
#print axioms ppt_tail_decompose
end
end LeanSuite.PPTSlot
