import Suite.PPTProductZerosActualBaseLabelDegreeInvariants

namespace LeanSuite.PPTSlot
open MvPolynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def pencilTriangleExponents (n : ℕ) (q : Sym2 (Fin (n+1))) : ℕ × ℕ :=
  ((seedSymInf q).val,(seedSymSup q).val-(seedSymInf q).val)

def pencilTriangleFinsupp (n : ℕ) (q : Sym2 (Fin (n+1))) : Bool →₀ ℕ :=
  Finsupp.single false (pencilTriangleExponents n q).1 +
  Finsupp.single true (pencilTriangleExponents n q).2

@[simp] theorem triangle_exp_false (n : ℕ) (q : Sym2 (Fin (n+1))) :
    pencilTriangleFinsupp n q false = (pencilTriangleExponents n q).1 := by
  simp [pencilTriangleFinsupp]

@[simp] theorem triangle_exp_true (n : ℕ) (q : Sym2 (Fin (n+1))) :
    pencilTriangleFinsupp n q true = (pencilTriangleExponents n q).2 := by
  simp [pencilTriangleFinsupp]

theorem pencil_triangle_finsupp_injective (n : ℕ) : Function.Injective (pencilTriangleFinsupp n) := by
  intro p q h
  have lo := congrFun (congrArg DFunLike.coe h) false
  have hi := congrFun (congrArg DFunLike.coe h) true
  simp only [triangle_exp_false,triangle_exp_true,pencilTriangleExponents] at lo hi
  have hp : (seedSymInf p).val ≤ (seedSymSup p).val := seedSymInf_le p
  have hq : (seedSymInf q).val ≤ (seedSymSup q).val := seedSymInf_le q
  exact seedSym_eq (Fin.ext lo) (Fin.ext (by omega))

/-- Every exponent of total degree at most n is encoded by precisely
one unordered pair on Fin(n+1). -/
theorem pencil_triangle_exponent_exists {n : ℕ} (s : Bool →₀ ℕ)
    (hs : s false+s true≤n) : ∃ q, pencilTriangleFinsupp n q=s := by
  let a : Fin (n+1) := ⟨s false,by omega⟩
  let b : Fin (n+1) := ⟨s false+s true,by omega⟩
  have ab : a≤b := by change s false≤s false+s true; omega
  let q := Sym2.mk (a,b)
  have lo : seedSymInf q=a := by change min a b=a; exact min_eq_left ab
  have hi : seedSymSup q=b := by change max a b=b; exact max_eq_right ab
  refine ⟨q,?_⟩
  ext u
  cases u
  · rw [triangle_exp_false]
    simp [pencilTriangleExponents,lo,a]
  · rw [triangle_exp_true]
    simp [pencilTriangleExponents,lo,hi,a,b]

theorem pencil_eval_triangle_coefficients (n : ℕ) (P : MvPolynomial Bool ℝ)
    (degree : P.totalDegree≤n) (z : ℝ × ℝ) :
    pencilEval z P =
      ∑ q : Sym2 (Fin (n+1)), P.coeff (pencilTriangleFinsupp n q) *
        (z.1 ^ (pencilTriangleExponents n q).1 * z.2 ^ (pencilTriangleExponents n q).2) := by
  classical
  let e : Sym2 (Fin (n+1)) ↪ (Bool →₀ ℕ) :=
    ⟨pencilTriangleFinsupp n,pencil_triangle_finsupp_injective n⟩
  have sub : P.support ⊆ Finset.univ.map e := by
    intro s hs
    have hd := (le_totalDegree hs).trans degree
    rw [Finsupp.sum_fintype] at hd
    · rw [Fintype.sum_bool,add_comm] at hd
      obtain ⟨q,hq⟩ := pencil_triangle_exponent_exists s hd
      exact Finset.mem_map.mpr ⟨q,Finset.mem_univ _,hq⟩
    · simp
  let f (s : Bool →₀ ℕ) := P.coeff s*(z.1^s false*z.2^s true)
  calc
    pencilEval z P = ∑ s ∈ P.support, f s := by
      unfold pencilEval
      rw [MvPolynomial.eval_eq']
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.prod_bool]
      simp [f,mul_comm]
    _ = ∑ s ∈ Finset.univ.map e, f s := by
      apply Finset.sum_subset sub
      intro s _ hs
      simp [f,MvPolynomial.not_mem_support_iff.mp hs]
    _ = _ := by
      simp [Finset.sum_map,e,f]

#print axioms pencil_triangle_exponent_exists
#print axioms pencil_eval_triangle_coefficients
end
end LeanSuite.PPTSlot
