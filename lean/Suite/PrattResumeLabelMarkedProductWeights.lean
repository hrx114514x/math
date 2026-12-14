import Suite.PrattResumeLabelActualBands
import Suite.PrattResumeLabelMarkedArithmetic

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000

def prattMarkedBandProducts {ι : Type*} [Fintype ι] (B : ι→Finset ℕ) : Finset ℕ :=
  (Finset.univ : Finset (∀ i,{p // p∈B i})).image (fun w=>∏ i,(w i).val)

def prattMarkedBandWeight {ι : Type*} [Fintype ι] (B : ι→Finset ℕ) (v : ℕ) : ℝ :=
  ∏ i,1/((1+((B i).filter (fun p=>p∣v)).card:ℕ):ℝ)

theorem pratt_marked_product_fiber_eq {ι : Type*} [Fintype ι]
    (B : ι→Finset ℕ) (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j)) (m : ℕ) :
    (prattMarkedBandProducts B).filter (fun a=>a∣m) =
      prattMarkedBandProducts (fun i=>(B i).filter (fun p=>p∣m)) := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨haB,haD⟩:=Finset.mem_filter.mp ha
    obtain ⟨w,_,Hw⟩:=Finset.mem_image.mp haB
    have hW (i : ι) : (w i).val∣m := by
      change (∏ j,(w j).val)=a at Hw
      exact (Finset.dvd_prod_of_mem (fun j=>(w j).val) (Finset.mem_univ i)).trans (Hw ▸ haD)
    exact Finset.mem_image.mpr
      ⟨fun i=>⟨(w i).val,Finset.mem_filter.mpr ⟨(w i).property,hW i⟩⟩,Finset.mem_univ _,Hw⟩
  · intro ha
    obtain ⟨w,_,rfl⟩:=Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨fun i=>⟨(w i).val,(Finset.mem_filter.mp (w i).property).1⟩,Finset.mem_univ _,rfl⟩,
        (pratt_marked_prime_product B hP hB m w).1⟩

/-- Actual marked-band product sum in the source, rather than a sum
    over an abstract source of assignments. First-present-band exclusion
    indicators can be added as factors ≤1. -/
theorem pratt_marked_product_weight_upper {ι : Type*} [Fintype ι]
    (B : ι→Finset ℕ) (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j)) (m : ℕ)
    (hA : ∀ i,((B i).filter (fun p=>p∣m)).Nonempty) :
    ∑ a∈(prattMarkedBandProducts B).filter (fun a=>a∣m),prattMarkedBandWeight B (m/a)≤1 := by
  classical
  let D (i : ι) := (B i).filter (fun p=>p∣m)
  have hInj := pratt_label_band_products_inj D
      (fun i p hp=>hP i p (Finset.mem_filter.mp hp).1) (fun i j h=>
        (hB i j h).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [pratt_marked_product_fiber_eq B hP hB m,prattMarkedBandProducts,Finset.sum_image
    (fun x _ y _ H=>hInj H)]
  exact pratt_marked_prime_transfer_upper B hP hB m hA

theorem pratt_marked_product_weight_exact {ι : Type*} [Fintype ι]
    (B : ι→Finset ℕ) (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j)) (m : ℕ)
    (hA : ∀ i,((B i).filter (fun p=>p∣m)).Nonempty) (hSq : ∀ i p,p∈B i→¬p^2∣m) :
    ∑ a∈(prattMarkedBandProducts B).filter (fun a=>a∣m),prattMarkedBandWeight B (m/a)=1 := by
  classical
  let D (i : ι) := (B i).filter (fun p=>p∣m)
  have hInj := pratt_label_band_products_inj D
      (fun i p hp=>hP i p (Finset.mem_filter.mp hp).1) (fun i j h=>
        (hB i j h).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [pratt_marked_product_fiber_eq B hP hB m,prattMarkedBandProducts,Finset.sum_image
    (fun x _ y _ H=>hInj H)]
  exact pratt_marked_prime_transfer_exact B hP hB m hA hSq

#print axioms pratt_marked_product_weight_exact
end
end Pratt
