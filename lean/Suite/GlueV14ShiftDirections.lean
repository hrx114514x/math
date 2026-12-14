import Suite.GlueV14Directions
import Suite.GlueV13ShiftBox
import Suite.GlueV13Swap

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

noncomputable def slopeFactor (s : ℂ) : Option PUnit → ℂ := fun a =>
  if a=none then 1 else s

theorem slopeFactor_product_slope_injective {K : Type} {s t c : ℂ} {v w : K → ℂ}
    (hv : v ≠ 0) (h : tensorVec (slopeFactor s) v = c • tensorVec (slopeFactor t) w) :
    s = t := by
  have h0 (k : K) : v k = c*w k := by
    have p := congrFun h (none,k)
    simpa [tensorVec,slopeFactor,Pi.smul_apply,smul_eq_mul] using p
  have h1 (k : K) : s*v k = t*v k := by
    have p := congrFun h (some PUnit.unit,k)
    simp [tensorVec,slopeFactor,Pi.smul_apply,smul_eq_mul] at p
    rw [p,h0 k]
    ring
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
  exact mul_right_cancel₀ hk (h1 k)

theorem infinite_slopes_are_directions {K : Type} [Fintype K]
    (X : Matrix (Option PUnit × K) (Option PUnit × K) ℂ)
    (h : ∀ s : ℂ, s ≠ 0 → ∃ z : K → ℂ, z ≠ 0 ∧
      tensorVec (slopeFactor s) z ∈ LinearMap.range X.mulVecLin) :
    (tensorDirections X).Infinite := by
  classical
  let t (k : ℕ) : ℂ := (k+1 : ℕ)
  have hn (k : ℕ) : t k ≠ 0 := by
    change ((k+1 : ℕ):ℂ) ≠ 0
    exact_mod_cast (Nat.succ_ne_zero k)
  choose z hz hr using fun k => h (t k) (hn k)
  let f (k : ℕ) := Submodule.span ℂ {tensorVec (slopeFactor (t k)) (z k)}
  have inj : Function.Injective f := by
    intro i j e
    have g : tensorVec (slopeFactor (t i)) (z i) ∈ f i := Submodule.mem_span_singleton_self _
    rw [e] at g
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp g
    have eq := slopeFactor_product_slope_injective (hz i) hc.symm
    change ((i+1 : ℕ):ℂ) = ((j+1 : ℕ):ℂ) at eq
    exact Nat.add_right_cancel (by exact_mod_cast eq : i+1=j+1)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨k,rfl⟩
  refine ⟨slopeFactor (t k),z k,?_,hr k,rfl⟩
  intro ho
  apply hz k
  funext i
  simpa [tensorVec,slopeFactor] using congrFun ho (none,i)

theorem shiftBox_infinite_directions (n : ℕ) (hn : 3 ≤ n) :
    (tensorDirections (shiftBox n)).Infinite ∧
    (tensorDirections (localPT (shiftBox n))).Infinite := by
  constructor <;> apply infinite_slopes_are_directions <;> intro t ht
  · obtain ⟨z,hz,hr⟩ := (GlueSeed.shift_seed_product_families n hn t ht).1
    let w := z ∘ optFin n
    have hw : w ≠ 0 := by
      intro e; apply hz; funext i
      simpa [w] using congrFun e ((optFin n).symm i)
    refine ⟨w,hw,?_⟩
    have e : tensorVec (slopeFactor t) w = (GlueSeed.productVec 1 t z) ∘ shiftLabel n := by
      ext ⟨a,b⟩
      cases a <;> simp [tensorVec,slopeFactor,w,shiftLabel,GlueSeed.productVec,Pi.smul_apply,smul_eq_mul]
    rw [e,shiftBox]
    exact submatrix_equiv_range (shiftLabel n) (rawShift n) _ hr
  · obtain ⟨z,hz,hr⟩ := (GlueSeed.shift_seed_product_families n hn t ht).2
    let w := z ∘ optFin n
    have hw : w ≠ 0 := by
      intro e; apply hz; funext i
      simpa [w] using congrFun e ((optFin n).symm i)
    refine ⟨w,hw,?_⟩
    have e : tensorVec (slopeFactor t) w = (GlueSeed.productVec 1 t z) ∘ shiftLabel n := by
      ext ⟨a,b⟩
      cases a <;> simp [tensorVec,slopeFactor,w,shiftLabel,GlueSeed.productVec,Pi.smul_apply,smul_eq_mul]
    rw [e,shiftBox,shiftLabel_pt]
    exact submatrix_equiv_range (shiftLabel n) (GlueSeed.ptFirst (rawShift n)) _ hr

theorem swapTensor_infinite_directions {J K : Type}
    [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    {X : Matrix (J × K) (J × K) ℂ} (hX : (tensorDirections X).Infinite) :
    (tensorDirections (swapTensor X)).Infinite := by
  classical
  let F : (J × K → ℂ) →ₗ[ℂ] (K × J → ℂ) :=
    { toFun := fun f => f ∘ Equiv.prodComm K J
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective F := by
    intro f g h
    funext p
    exact congrFun h ((Equiv.prodComm J K) p)
  have hm : Submodule.map F '' tensorDirections X ⊆ tensorDirections (swapTensor X) := by
    rintro _ ⟨W,⟨a,b,hn,hr,rfl⟩,rfl⟩
    have hprod : F (tensorVec a b) = tensorVec b a := by
      ext ⟨i,j⟩
      change a j*b i=b i*a j
      ring
    refine ⟨b,a,?_,swapTensor_range_product X a b hr,?_⟩
    · rw [← hprod]; intro e
      exact hn (hinj (e.trans (map_zero F).symm))
    · rw [Submodule.map_span,Set.image_singleton,hprod]
  exact (hX.image (Submodule.map_injective_of_injective hinj).injOn).mono hm

#print axioms shiftBox_infinite_directions
#print axioms swapTensor_infinite_directions
end LeanSuite.GlueV10
