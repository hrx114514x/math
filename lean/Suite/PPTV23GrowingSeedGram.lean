import Suite.PPTV23PSDUniformEntries
import Suite.PPTV15CompletionPT

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]

def seedColumnTop (d : B→ℝ) (Q : B→B→ℝ) : Fin 3 → B → B → ℝ :=
  Fin.cases (fun i j => if i=j then 1 else 0)
    (Fin.cases (fun i j => if i=j then d j else 0) (fun _ => Q))

def seedColumnBottom (h : ℝ) (s : B→ℝ) : Fin 3→B→ℝ :=
  Fin.cases 0 (Fin.cases (fun _ => Real.sqrt h) (fun _ j => -Real.sqrt h*s j))

def growingSeedColumns (d : B→ℝ) (Q : B→B→ℝ) (h : ℝ) (s : B→ℝ) :
    Matrix (Option B) (Fin 3×B) ℂ :=
  fun r p => ((Option.casesOn r (seedColumnBottom h s p.1 p.2)
    (fun i => seedColumnTop d Q p.1 i p.2)):ℂ)

def growingSeedGram (d : B→ℝ) (Q : B→B→ℝ) (h : ℝ) (s : B→ℝ) :
    Matrix (Fin 3×B) (Fin 3×B) ℂ :=
  (growingSeedColumns d Q h s)ᴴ * growingSeedColumns d Q h s

theorem growing_seed_gram_psd (d : B→ℝ) (Q : B→B→ℝ) (h : ℝ) (s : B→ℝ) :
    (growingSeedGram d Q h s).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

theorem growingSeedGram_formula (d : B→ℝ) (Q : B→B→ℝ) (h : ℝ) (s : B→ℝ)
    (i j : Fin 3) (a b : B) :
    growingSeedGram d Q h s (i,a) (j,b)=
      ((seedColumnBottom h s i a*seedColumnBottom h s j b+
        ∑ k,seedColumnTop d Q i k a*seedColumnTop d Q j k b:ℝ):ℂ) := by
  simp only [growingSeedGram,growingSeedColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_sum,Fintype.sum_option,
    ← Complex.ofReal_add,Option.casesOn]

theorem growingSeedGram_global_sym (d : B→ℝ) (Q : B→B→ℝ) (h : ℝ) (s : B→ℝ)
    (p q : Fin 3×B) : growingSeedGram d Q h s p q=growingSeedGram d Q h s q p := by
  rcases p with ⟨i,a⟩
  rcases q with ⟨j,b⟩
  rw [growingSeedGram_formula,growingSeedGram_formula]
  simp only [mul_comm]

theorem growing_seed_blocks_symmetric (d : B→ℝ) (Q : B→B→ℝ) (s : B→ℝ) (h : ℝ)
    (h0 : 0≤h) (qs : ∀ a b,Q a b=Q b a)
    (comm : ∀ a b,(d a-d b)*Q a b=h*(s b-s a))
    (i j : Fin 3) (a b : B) :
    growingSeedGram d Q h s (i,a) (j,b)=growingSeedGram d Q h s (i,b) (j,a) := by
  have off (x y : B) : d x*Q x y-Real.sqrt h*(Real.sqrt h*s y)=
      d y*Q y x-Real.sqrt h*(Real.sqrt h*s x) := by
    rw [← qs x y]
    have e := Real.mul_self_sqrt h0
    calc
      _ = d x*Q x y-h*s y := by linear_combination -(s y)*e
      _ = d y*Q x y-h*s x := by linear_combination comm x y
      _ = _ := by linear_combination (s x)*e
  have sel (a : B) (r : ℝ) (f : B→ℝ) :
      (∑ x,(if x=a then r else 0)*f x)=r*f a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ h; simp [h]
    · simp
  have selR (a : B) (r : ℝ) (f : B→ℝ) :
      (∑ x,f x*(if x=a then r else 0))=f a*r := by
    simp_rw [mul_comm (f _)]
    rw [sel]
  have s1 (a b : B) : (∑ x,(if x=a then d a else 0)*Q x b)=d a*Q a b := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ h; simp [h]
    · simp
  have s2 (a b : B) : (∑ x,Q x b*(if x=a then d a else 0))=d a*Q a b := by
    simp_rw [mul_comm (Q _ b)]
    exact s1 a b
  rw [growingSeedGram_formula,growingSeedGram_formula]
  congr 1
  have all (x : Fin 3) : x=0 ∨ x=1 ∨ x=2 := by fin_cases x <;> decide
  have one : (1:Fin 3)=(0:Fin 2).succ := rfl
  have two : (2:Fin 3)=((0:Fin 1).succ).succ := rfl
  rcases all i with rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl <;>
    simp only [one,two,seedColumnTop,seedColumnBottom,Fin.cases_zero,Fin.cases_succ,Pi.zero_apply,zero_mul,mul_zero,zero_add]
  all_goals first
    | apply Finset.sum_congr rfl; intro k _; ring; done
    | congr 1; apply Finset.sum_congr rfl; intro k _; ring; done
    | (by_cases eq : a=b <;> simp [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.ite_mul,Finset.mul_ite,eq,Ne.symm eq,qs]); done
    | rw [s1,s1]; linear_combination off a b
    | (rw [sel,sel]; by_cases h : a=b; · subst b; rfl; · simp [h,Ne.symm h]); done
    | rw [sel,sel,one_mul,one_mul,qs]
    | rw [selR,selR,mul_one,mul_one,qs]
    | rw [s2,s2]; linear_combination off b a
    | rw [show -Real.sqrt h * s a * (-Real.sqrt h * s b)=(-Real.sqrt h * s b)*(-Real.sqrt h*s a) from mul_comm _ _]
      congr 1
      apply Finset.sum_congr rfl; intro k _; ring; done
    | skip
  all_goals
    by_cases e : a=b
    · subst b; rfl
    · rw [sel,sel]
      simp [e,Ne.symm e]

theorem growingSeedGram_both_PT (d : B→ℝ) (Q : B→B→ℝ) (s : B→ℝ) (h : ℝ)
    (h0 : 0≤h) (qs : ∀ a b,Q a b=Q b a)
    (comm : ∀ a b,(d a-d b)*Q a b=h*(s b-s a)) :
    ptWord (growingSeedGram d Q h s)=growingSeedGram d Q h s ∧
      ptLabel (growingSeedGram d Q h s)=growingSeedGram d Q h s := by
  constructor
  · ext ⟨i,a⟩ ⟨j,b⟩
    exact (growing_seed_blocks_symmetric d Q s h h0 qs comm i j a b).symm
  · ext ⟨i,a⟩ ⟨j,b⟩
    change growingSeedGram d Q h s (j,a) (i,b)=growingSeedGram d Q h s (i,a) (j,b)
    rw [growingSeedGram_global_sym d Q h s (j,a) (i,b)]
    exact (growing_seed_blocks_symmetric d Q s h h0 qs comm i j a b).symm

#print axioms growingSeedGram_both_PT
end
end LeanSuite.PPTSlot
