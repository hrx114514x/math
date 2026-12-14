import Suite.PrattV14ScaleVariation
import Suite.PrattResumeScaleKernel

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1050000

def prattPathMass (B : ℕ→Finset ℕ) (G : ℕ→Prop) [DecidablePred G] (W : ℕ→ℝ) :
    List ℕ→ℕ→ℝ
  | [],_ => 1
  | i::is,n => ∑ m∈(B i).filter (fun m=>G (m*n+1)),W m*prattPathMass B G W is (m*n+1)

def pairedScaleDrop : List ℕ→ℕ
  | i::j::xs => (i-j)+pairedScaleDrop xs
  | _ => 0

def adjacentScaleDrop : List ℕ→ℕ
  | i::j::xs => (i-j)+adjacentScaleDrop (j::xs)
  | _ => 0

theorem adjacentScaleDrop_pair_sum (is : List ℕ) :
    adjacentScaleDrop is = pairedScaleDrop is+pairedScaleDrop is.tail := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      cases is with
      | nil => rfl
      | cons j js =>
          simp only [adjacentScaleDrop,pairedScaleDrop,List.tail_cons]
          change adjacentScaleDrop (j::js)=pairedScaleDrop (j::js)+pairedScaleDrop js at ih
          omega

private theorem pratt_path_mass_even
    (B : ℕ→Finset ℕ) (G : ℕ→Prop) [DecidablePred G]
    (W : ℕ→ℝ) (hW : ∀ m,0≤W m) (C : ℝ) (hC : 0≤C)
    (hOne : ∀ i n, G n → (∑ m∈(B i).filter (fun m=>G (m*n+1)),W m)≤C)
    (hTwo : ∀ i j n, G n →
      (∑ m∈(B i).filter (fun m=>G (m*n+1)),
        W m*(∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),W h)) ≤ C^2*((1:ℝ)/2)^(i-j))
    (is : List ℕ) (n : ℕ) (hn : G n) :
    prattPathMass B G W is n≤C^is.length*((1:ℝ)/2)^(pairedScaleDrop is) := by
  classical
  cases is with
  | nil => simp [prattPathMass,pairedScaleDrop]
  | cons i is =>
    cases is with
    | nil => simpa [prattPathMass,pairedScaleDrop] using hOne i n hn
    | cons j js =>
      let D := C^js.length*((1:ℝ)/2)^(pairedScaleDrop js)
      have hd : 0≤D := by unfold D; positivity
      have hInner (m : ℕ) :
          prattPathMass B G W (j::js) (m*n+1) ≤
            (∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),W h)*D := by
        rw [prattPathMass,Finset.sum_mul]
        apply Finset.sum_le_sum
        intro h hh
        exact mul_le_mul_of_nonneg_left
          (pratt_path_mass_even B G W hW C hC hOne hTwo js (h*(m*n+1)+1)
            (Finset.mem_filter.mp hh).2) (hW h)
      calc
        _ ≤ ∑ m∈(B i).filter (fun m=>G (m*n+1)),
            W m*((∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),W h)*D) := by
          rw [prattPathMass]
          exact Finset.sum_le_sum (fun m _ =>mul_le_mul_of_nonneg_left (hInner m) (hW m))
        _ ≤ C^2*((1:ℝ)/2)^(i-j)*D := by
          simp_rw [←mul_assoc]
          rw [←Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hTwo i j n hn) hd
        _ = _ := by unfold D; simp only [List.length_cons,pairedScaleDrop,pow_succ,pow_add]; ring
termination_by is.length

/-- Group true successive multipliers in disjoint pairs. Both orientations
    are available, and the weights are summed through the actual successor
    map m*n+1 with every intermediate label checked. -/
theorem pratt_path_mass_pairing
    (B : ℕ→Finset ℕ) (G : ℕ→Prop) [DecidablePred G]
    (W : ℕ→ℝ) (hW : ∀ m,0≤W m) (C : ℝ) (hC : 0≤C)
    (hOne : ∀ i n, G n → (∑ m∈(B i).filter (fun m=>G (m*n+1)),W m)≤C)
    (hTwo : ∀ i j n, G n →
      (∑ m∈(B i).filter (fun m=>G (m*n+1)),
        W m*(∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),W h)) ≤ C^2*((1:ℝ)/2)^(i-j))
    (is : List ℕ) :
    (∀ n,G n→prattPathMass B G W is n≤C^is.length*((1:ℝ)/2)^(pairedScaleDrop is)) ∧
    (∀ n,G n→prattPathMass B G W is n≤C^is.length*((1:ℝ)/2)^(pairedScaleDrop is.tail)) := by
  classical
  refine ⟨pratt_path_mass_even B G W hW C hC hOne hTwo is,?_⟩
  intro n hn
  cases is with
  | nil => simp [prattPathMass,pairedScaleDrop]
  | cons i is =>
      let D := C^is.length*((1:ℝ)/2)^(pairedScaleDrop is)
      have hd : 0≤D := by unfold D; positivity
      calc
        _ ≤ ∑ m∈(B i).filter (fun m=>G (m*n+1)),W m*D := by
          rw [prattPathMass]
          exact Finset.sum_le_sum (fun m hm=>mul_le_mul_of_nonneg_left
            (pratt_path_mass_even B G W hW C hC hOne hTwo is (m*n+1)
              (Finset.mem_filter.mp hm).2) (hW m))
        _ ≤ C*D := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hOne i n hn) hd
        _ = _ := by unfold D; simp only [List.length_cons,pow_succ,List.tail_cons]; ring

#print axioms adjacentScaleDrop_pair_sum
#print axioms pratt_path_mass_pairing
end
end Pratt
