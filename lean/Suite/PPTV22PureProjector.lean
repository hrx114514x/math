import Suite.PPTV22LinearWitnessRobust
import Mathlib.Analysis.Convex.Topology

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "C" => Matrix (A×B) (A×B) ℂ

def pureProductProjector (a : A→ℂ) (b : B→ℂ) : C :=
  pairOuter (prodVec a b) (prodVec a b)

theorem pure_prod_trace (a : A→ℂ) (b : B→ℂ) :
    (pureProductProjector a b).trace.re=quadSize a*quadSize b := by
  simp only [Matrix.trace,Matrix.diag_apply,Complex.re_sum,pureProductProjector,pairOuter,prodVec,
    quadSize,Fintype.sum_prod_type,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_mul,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem pure_prod_psd (a : A→ℂ) (b : B→ℂ) :
    (pureProductProjector a b).PosSemidef := by
  let E : Matrix (A×B) Unit ℂ := fun i _ => prodVec a b i
  have e : E*Eᴴ=pureProductProjector a b := by ext p q; simp [E,Matrix.mul_apply,pureProductProjector,pairOuter]
  rw [← e]
  exact Matrix.posSemidef_self_mul_conjTranspose E

theorem quadSize_real_smul {D : Type} [Fintype D] (d : ℝ) (v : D→ℂ) :
    quadSize ((d:ℂ)•v)=d^2*quadSize v := by
  simp only [quadSize,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,Complex.normSq_ofReal,Finset.mul_sum,pow_two]

theorem quadSize_pos_of_ne_zero {D : Type} [Fintype D] (v : D→ℂ) (h : v≠0) :
    0<quadSize v := by
  have hn : ∃ i, v i≠0 := by
    by_contra! hn
    exact h (funext hn)
  obtain ⟨i,hi⟩ := hn
  have q := Finset.single_le_sum (f := fun j => Complex.normSq (v j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  exact (Complex.normSq_pos.mpr hi).trans_le q

theorem pure_product_one_trace (a : A→ℂ) (b : B→ℂ) :
    ∃ p : ℝ, 0≤p ∧ p=(pureProductProjector a b).trace.re ∧
      ∃ a' b', quadSize a'≤1 ∧ quadSize b'≤1 ∧ pureProductProjector a b=p•pureProductProjector a' b' := by
  let p := quadSize a*quadSize b
  refine ⟨p,mul_nonneg (quadSize_nonneg _) (quadSize_nonneg _),(pure_prod_trace a b).symm,?_⟩
  by_cases ha : a=0
  · subst a; exact ⟨0,0,by simp [quadSize],by simp [quadSize],by ext i j; simp [pureProductProjector,pairOuter,prodVec,p]⟩
  by_cases hb : b=0
  · subst b; exact ⟨0,0,by simp [quadSize],by simp [quadSize],by ext i j; simp [pureProductProjector,pairOuter,prodVec,p]⟩
  let u := (Real.sqrt (quadSize a))⁻¹
  let v := (Real.sqrt (quadSize b))⁻¹
  have ea : u^2*quadSize a=1 := by
    have hu := Real.sq_sqrt (quadSize_nonneg a)
    have hp := (Real.sqrt_pos.2 (quadSize_pos_of_ne_zero a ha)).ne'
    dsimp [u]
    rw [inv_pow]
    nth_rw 2 [← hu]
    exact inv_mul_cancel₀ (pow_ne_zero _ hp)
  have eb : v^2*quadSize b=1 := by
    have hu := Real.sq_sqrt (quadSize_nonneg b)
    have hp := (Real.sqrt_pos.2 (quadSize_pos_of_ne_zero b hb)).ne'
    dsimp [v]
    rw [inv_pow]
    nth_rw 2 [← hu]
    exact inv_mul_cancel₀ (pow_ne_zero _ hp)
  refine ⟨(u:ℂ)•a,(v:ℂ)•b, by rw [quadSize_real_smul,ea],by rw [quadSize_real_smul,eb],?_⟩
  have e : (p*u^2*v^2:ℝ)=1 := by
    dsimp [p]
    calc
      _ = (u^2*quadSize a)*(v^2*quadSize b) := by ring
      _ = 1 := by simp [ea,eb]
  have ec := congrArg (fun x : ℝ => (x:ℂ)) e
  push_cast at ec
  ext i j
  simp only [pureProductProjector,pairOuter,prodVec,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply,
    Complex.real_smul,Complex.star_def,map_mul,Complex.conj_ofReal]
  linear_combination -(a i.1*b i.2*(starRingEnd ℂ) (a j.1)*(starRingEnd ℂ) (b j.2))*ec

#print axioms pure_product_one_trace
end
end LeanSuite.PPTSlot
