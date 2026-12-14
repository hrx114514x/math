import Suite.RankV10LiteralEdgeBoundBase
import Suite.RankV10ProductFreeRankOne
namespace PPTRank
open scoped Matrix InnerProductSpace Classical
set_option maxHeartbeats 3450000
/-- A literal product-free crossed Gram range excludes any matched
row, whether the underlying PPT operation is extreme or not. -/
theorem literal_product_free_gram_forbids_matched_product_rows
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E')
    (a : Basis I ℂ A) (b : Basis J ℂ B)
    (X : Matrix (I×J) (I×J) ℂ) (hX : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)))
    (free : ∀ l : I→ℂ,∀ r : J→ℂ,
      (fun p : I×J => l p.1*r p.2)≠0 → (fun p : I×J => l p.1*r p.2)∉LinearMap.range X.mulVecLin) :
    NoMatchedProductRow (fun a b => C a b) Cp := by
  classical
  intro u up l r hu hup hnz hrow hrowp
  obtain ⟨x,y,h⟩ := hnz
  have hl : l≠0 := fun H => h (by rw [H,LinearMap.zero_apply,zero_mul])
  have hr : r≠0 := fun H => h (by rw [H,LinearMap.zero_apply,mul_zero])
  have hL : ∃ i,l (a i)≠0 := by
    apply Classical.byContradiction
    intro H
    apply hl
    apply a.ext
    intro i
    exact Classical.byContradiction fun hi => H ⟨i,hi⟩
  have hR : ∃ j,r (b j)≠0 := by
    apply Classical.byContradiction
    intro H
    apply hr
    apply b.ext
    intro i
    exact Classical.byContradiction fun hi => H ⟨i,hi⟩
  obtain ⟨i,hi⟩ := hL
  obtain ⟨j,hj⟩ := hR
  obtain ⟨hn,hm⟩ := abstract_product_row_forces_product_in_range
    (fun i j => C (a i) (b j)) X hX u hu (fun i => l (a i)) (fun j => r (b j))
    (fun i j => hrow (a i) (b j)) ⟨i,j,mul_ne_zero hi hj⟩
  exact free (fun i => star (l (a i))) (fun j => star (r (b j))) hn hm
#print axioms literal_product_free_gram_forbids_matched_product_rows
end PPTRank

