import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

/-- An actual earlier-group pair is charged once to the global ordered
pair table; the dependent local coordinate types cost nothing. -/
theorem source_earlier_pair_subledger {I Q Z : Type*}
    (A : Finset I) (V : Finset Q) (P : I → Type*) [∀ a,Fintype (P a)]
    (D : Finset Z) (f : ∀ a,P a → Q → Z) (w : Z → ℝ)
    (hw : ∀ z ∈ D,0 ≤ w z)
    (hf : ∀ q ∈ V,∀ a ∈ A,∀ p : P a,f a p q ∈ D)
    (hi : ∀ q ∈ V,∀ q' ∈ V,∀ a ∈ A,∀ a' ∈ A,
      ∀ (p : P a) (p' : P a'), f a p q = f a' p' q' → q=q' ∧ (⟨a,p⟩ : Sigma P)=⟨a',p'⟩) :
    (∑ q ∈ V,∑ a ∈ A,∑ p : P a,w (f a p q)) ≤ ∑ z ∈ D,w z := by
  let F := V.sigma (fun _ => A.sigma (fun a => (Finset.univ : Finset (P a))))
  let g (z : Sigma (fun _ : Q => Sigma P)) := f z.2.1 z.2.2 z.1
  have hg : F.image g ⊆ D := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hq,h⟩ := Finset.mem_sigma.mp ht
    have ha := (Finset.mem_sigma.mp h).1
    exact hf t.1 hq t.2.1 ha t.2.2
  have hinj : Set.InjOn g F := by
    intro t ht t' ht' he
    have H := Finset.mem_sigma.mp ht
    have H' := Finset.mem_sigma.mp ht'
    obtain ⟨hq,hs⟩ := hi t.1 H.1 t'.1 H'.1 t.2.1 (Finset.mem_sigma.mp H.2).1
      t'.2.1 (Finset.mem_sigma.mp H'.2).1 t.2.2 t'.2.2 he
    exact Sigma.ext hq (heq_of_eq hs)
  calc
    _ = ∑ t ∈ F,w (g t) := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl (fun q _ =>
        (Finset.sum_sigma A (fun a => (Finset.univ : Finset (P a)))
          (fun e : Sigma P => w (f e.1 e.2 q))).symm)
    _ = ∑ z ∈ F.image g,w z := (Finset.sum_image
      (fun a ha b hb hab => hinj ha hb hab)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hg (fun z hz _ => hw z hz)

#print axioms source_earlier_pair_subledger
end
end QuantitativePratt
