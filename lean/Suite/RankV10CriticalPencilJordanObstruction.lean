import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic

namespace PPTRank

def sparseJordan (x : Fin 4 → ℂ) : Fin 4 → ℂ := ![x 1,x 2,x 3,0]
def sparseJordanPencil (x : Fin 4 → ℂ) (y : Fin 2 → ℂ) : Fin 4 → ℂ :=
  fun i => y 0*x i + y 1*sparseJordan x i

/-- The zero set is exactly one vertical product point: a single
rank-one first direction and a single rank-one second direction. -/
theorem sparse_jordan_zeros
    (x : Fin 4 → ℂ) (y : Fin 2 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    sparseJordanPencil x y = 0 ↔ y 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · intro H
    have h0 : y 0*x 0+y 1*x 1=0 := congrFun H 0
    have h1 : y 0*x 1+y 1*x 2=0 := congrFun H 1
    have h2 : y 0*x 2+y 1*x 3=0 := congrFun H 2
    have h3 : y 0*x 3+y 1*0=0 := congrFun H 3
    have hy0 : y 0=0 := by
      by_contra hn
      have hx3 : x 3=0 := (mul_eq_zero.mp (by simpa using h3)).resolve_left hn
      have hx2 : x 2=0 := (mul_eq_zero.mp (by simpa [hx3] using h2)).resolve_left hn
      have hx1 : x 1=0 := (mul_eq_zero.mp (by simpa [hx2] using h1)).resolve_left hn
      have hx0 : x 0=0 := (mul_eq_zero.mp (by simpa [hx1] using h0)).resolve_left hn
      exact hx (by funext k; fin_cases k <;> assumption)
    have hy1 : y 1 ≠ 0 := by
      intro h
      exact hy (by funext k; fin_cases k <;> assumption)
    exact ⟨hy0,(mul_eq_zero.mp (by simpa [hy0] using h0)).resolve_left hy1,
      (mul_eq_zero.mp (by simpa [hy0] using h1)).resolve_left hy1,
      (mul_eq_zero.mp (by simpa [hy0] using h2)).resolve_left hy1⟩
  · rintro ⟨hy0,hx1,hx2,hx3⟩
    funext k
    fin_cases k <;> simp [sparseJordanPencil,sparseJordan,hy0,hx1,hx2,hx3]

/-- A vertical component with excess multiplicity alone does not
imply spanning: its two normal derivative images have a common unit axis. -/
theorem sparse_jordan_critical_counterexample :
    (∀ x : Fin 4 → ℂ, x ≠ 0 → ∃ y : Fin 2 → ℂ, sparseJordanPencil x y ≠ 0) ∧
    (∀ x : Fin 4 → ℂ, ∀ y : Fin 2 → ℂ, y ≠ 0 →
      sparseJordanPencil x y = 0 → ∃ c : ℂ, x = ![c,0,0,0]) ∧
    (∀ x : Fin 4 → ℂ, x ≠ 0 → ((∃ y : Fin 2 → ℂ, y ≠ 0 ∧ sparseJordanPencil x y = 0) ↔
       x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0)) ∧
    (sparseJordanPencil ![1,0,0,0] ![1,0] = ![1,0,0,0] ∧
     sparseJordanPencil ![0,1,0,0] ![0,1] = ![1,0,0,0]) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    refine ⟨![1,0],fun H => hx ?_⟩
    funext i
    have hi := congrFun H i
    exact (by change 1*x i+0*sparseJordan x i=0 at hi; simpa using hi)
  · intro x y hy H
    by_cases hx : x=0
    · exact ⟨0,by funext k; fin_cases k <;> simp [hx]⟩
    · obtain ⟨_,h1,h2,h3⟩ := (sparse_jordan_zeros x y hx hy).mp H
      exact ⟨x 0,by funext k; fin_cases k <;> simp [h1,h2,h3]⟩
  · intro x hx
    constructor
    · rintro ⟨y,hy,H⟩
      exact (sparse_jordan_zeros x y hx hy).mp H |>.2
    · rintro ⟨h1,h2,h3⟩
      have hn : (![0,1] : Fin 2 → ℂ) ≠ 0 := by
        intro h
        have hr := congrFun h 1
        norm_num at hr
      exact ⟨![0,1],hn,(sparse_jordan_zeros x _ hx hn).mpr ⟨rfl,h1,h2,h3⟩⟩
  · constructor <;> (funext i; fin_cases i <;> simp [sparseJordanPencil,sparseJordan])

#print axioms sparse_jordan_zeros
#print axioms sparse_jordan_critical_counterexample
end PPTRank
