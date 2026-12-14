import Suite.GlueV11Place
import Suite.RankV10LiteralEdgeBoundBase
namespace PPTRank
open LeanSuite.GlueV10
open scoped Matrix ComplexOrder Kronecker
set_option maxHeartbeats 800000

def LiteralProductFree {I J : Type} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ) : Prop :=
  ∀ (x : I→ℂ) (y : J→ℂ), tensorVec x y ≠ 0 →
    tensorVec x y ∉ LinearMap.range X.mulVecLin

/-- Recover the literal input range via the tensor of local left inverses;
the recovered product cannot vanish unless the ambient product was zero. -/
theorem local_injective_congr_range_pullback
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    (A : Matrix K I ℂ) (B : Matrix L J ℂ) (Ai : Matrix I K ℂ) (Bi : Matrix J L ℂ)
    (hA : Ai*A=1) (hB : Bi*B=1)
    (X : Matrix (I×J) (I×J) ℂ) (v : K×L→ℂ)
    (mem : v∈LinearMap.range (localCongr A B X).mulVecLin) :
    (Ai ⊗ₖ Bi)*ᵥv ∈ LinearMap.range X.mulVecLin ∧
    (A ⊗ₖ B)*ᵥ((Ai ⊗ₖ Bi)*ᵥv)=v := by
  classical
  let S := A ⊗ₖ B
  let T := Ai ⊗ₖ Bi
  have hTS : T*S=1 := by
    dsimp only [T,S]
    rw [←Matrix.mul_kronecker_mul,hA,hB,Matrix.one_kronecker_one]
  obtain ⟨w, hw⟩ := mem
  change (S*X*Sᴴ)*ᵥw=v at hw
  have hv : T*ᵥv=X*ᵥ(Sᴴ*ᵥw) := by
    rw [←hw,Matrix.mulVec_mulVec,←Matrix.mul_assoc,←Matrix.mul_assoc,hTS,Matrix.one_mul,
      ←Matrix.mulVec_mulVec]
  refine ⟨⟨Sᴴ*ᵥw,hv.symm⟩,?_⟩
  change S*ᵥ(T*ᵥv)=v
  rw [hv,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  exact hw

theorem literal_product_free_preserved_by_local_injection
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    (A : Matrix K I ℂ) (B : Matrix L J ℂ) (Ai : Matrix I K ℂ) (Bi : Matrix J L ℂ)
    (hA : Ai*A=1) (hB : Bi*B=1) (X : Matrix (I×J) (I×J) ℂ)
    (free : LiteralProductFree (I:=I) (J:=J) X) :
    LiteralProductFree (I:=K) (J:=L) (localCongr A B X) := by
  intro a b nz m
  obtain ⟨h,fix⟩ := local_injective_congr_range_pullback A B Ai Bi hA hB X _ m
  have nz' : tensorVec (Ai*ᵥa) (Bi*ᵥb)≠0 := by
    rw [←kron_on_product]
    intro h
    rw [h,Matrix.mulVec_zero] at fix
    exact nz fix.symm
  rw [kron_on_product] at h
  exact free _ _ nz' h

/-- An embedded edge matrix can be restricted back to its original
local spaces. A matched source product would give a matched ambient product. -/
theorem literal_edge_reflects_through_local_injection
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    (A : Matrix K I ℂ) (B : Matrix L J ℂ) (Ai : Matrix I K ℂ) (Bi : Matrix J L ℂ)
    (hA : Ai*A=1) (hB : Bi*B=1) (X : Matrix (I×J) (I×J) ℂ)
    (edge : LiteralPPTEdge (I:=K) (J:=L) (localCongr A B X)) : LiteralPPTEdge (I:=I) (J:=J) X := by
  classical
  intro a b hn mem mp
  change tensorVec a b ≠ 0 at hn
  change tensorVec a b ∈ LinearMap.range X.mulVecLin at mem
  change tensorVec (fun i => star (a i)) b ∈ LinearMap.range (localPT X).mulVecLin at mp
  have em := localCongr_product_range A B Ai Bi hA hB X mem
  rw [kron_on_product] at em
  have en : tensorVec (A*ᵥa) (B*ᵥb)≠0 := by
    rw [←kron_on_product]
    intro h
    have z : (Ai ⊗ₖ Bi)*ᵥ ((A ⊗ₖ B)*ᵥ tensorVec a b)=tensorVec a b := by
      rw [Matrix.mulVec_mulVec,←Matrix.mul_kronecker_mul,hA,hB,Matrix.one_kronecker_one,Matrix.one_mulVec]
    rw [h,Matrix.mulVec_zero] at z
    exact hn z.symm
  have hAc : Ai.map star * A.map star=1 := by
    change Ai.map (starRingEnd ℂ) * A.map (starRingEnd ℂ)=1
    rw [←Matrix.map_mul,hA]
    exact Matrix.map_one (starRingEnd ℂ) (map_zero (starRingEnd ℂ)) (map_one (starRingEnd ℂ))
  have ep := localCongr_product_range (A.map star) B (Ai.map star) Bi hAc hB (localPT X) mp
  rw [kron_on_product,←localPT_congr] at ep
  have hc : A.map star *ᵥ (fun i => star (a i))=fun i => star ((A*ᵥa) i) := by
    funext i
    change (∑ j,star (A i j)*star (a j))=(starRingEnd ℂ) (∑ j,A i j*a j)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change star (A i j)*star (a j)=star (A i j*a j)
    rw [star_mul,mul_comm]
  rw [hc] at ep
  exact edge (A*ᵥa) (B*ᵥb) en em ep

#print axioms literal_product_free_preserved_by_local_injection
#print axioms literal_edge_reflects_through_local_injection
end PPTRank
