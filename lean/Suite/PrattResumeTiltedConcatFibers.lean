import Suite.PrattResumeTiltedWords
namespace Pratt
open scoped BigOperators
noncomputable section
theorem pratt_tilted_concat_fibers (σ : ℕ) (τ : ℝ) (q : ℕ) (After : Finset (List ℕ))
    (pre tail : List ℕ→List ℕ)
    (hSplit : ∀ w∈After,pre w++tail w=w)
    (hpPos : ∀ p∈After.image pre,1<readPrimePath q p) :
    ∑ w∈After,prattTiltedWord σ τ q w =
      ∑ p∈After.image pre,prattTiltedWord σ τ q p *
        ∑ v∈((After.filter fun w=>pre w=p).image tail),prattTiltedWord σ τ (readPrimePath q p) v := by
  classical
  let W := After.image pre
  let hV (p : List ℕ) := ∑ v∈((After.filter fun w=>pre w=p).image tail),
    prattTiltedWord σ τ (readPrimePath q p) v
  change _ = ∑ p∈W,prattTiltedWord σ τ q p*hV p
  rw [← Finset.sum_fiberwise_of_maps_to
    (show ∀ w∈After,pre w∈W from fun w hw=>Finset.mem_image_of_mem _ hw)]
  apply Finset.sum_congr rfl
  intro p hp
  let F := After.filter (fun w=>pre w=p)
  have hInj : ∀ x∈F,∀ y∈F,tail x=tail y→x=y := by
    intro x hx y hy E
    obtain ⟨hxA,hxp⟩:=Finset.mem_filter.mp hx
    obtain ⟨hyA,hyp⟩:=Finset.mem_filter.mp hy
    calc
      x = p++tail x := by rw [←hxp,hSplit x hxA]
      _ = p++tail y := by rw [E]
      _ = y := by rw [←hyp,hSplit y hyA]
  have hpQ := hpPos p hp
  change (∑ w∈F,prattTiltedWord σ τ q w)=prattTiltedWord σ τ q p*(∑ v∈F.image tail,prattTiltedWord σ τ (readPrimePath q p) v)
  rw [Finset.sum_image hInj,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨hwA,hwp⟩:=Finset.mem_filter.mp hw
  have HW : p++tail w=w := by rw [←hwp,hSplit w hwA]
  conv_lhs => rw [←HW]
  exact pratt_tilted_word_mul σ τ q p (tail w) hpQ
#print axioms pratt_tilted_concat_fibers
end
end Pratt
