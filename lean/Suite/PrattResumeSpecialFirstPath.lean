import Suite.PrattResumePathDyadicTail

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1250000

def prattSpecialFirstMass
    (A : Finset ℕ) (B : ℕ→Finset ℕ) (G : ℕ→Prop) [DecidablePred G]
    (W : ℕ→ℝ) (is : List ℕ) (n : ℕ) : ℝ :=
  ∑ m∈A.filter (fun m=>G (m*n+1)),W m*prattPathMass B G W is (m*n+1)

/-- Treat all exceptional first multipliers as one virtual scale L.
    The two pairings spend a single overall budget F, not one F per step. -/
theorem pratt_special_first_descent
    (A : Finset ℕ) (B : ℕ→Finset ℕ) (G : ℕ→Prop) [DecidablePred G]
    (W : ℕ→ℝ) (hW : ∀ m,0≤W m) (C F : ℝ) (hC : 0≤C) (hF : 0≤F) (L : ℕ)
    (hOne : ∀ i n, G n → (∑ m∈(B i).filter (fun m=>G (m*n+1)),W m)≤C)
    (hTwo : ∀ i j n, G n →
      (∑ m∈(B i).filter (fun m=>G (m*n+1)),
        W m*(∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),W h)) ≤ C^2*((1:ℝ)/2)^(i-j))
    (hFirst : ∀ n,G n→(∑ m∈A.filter (fun m=>G (m*n+1)),W m)≤F*C)
    (hFirstPair : ∀ j n,G n→
      (∑ m∈A.filter (fun m=>G (m*n+1)),
        W m*(∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),W h)) ≤ F*C^2*((1:ℝ)/2)^(L-j))
    (is : List ℕ) (n : ℕ) (hn : G n) :
    prattSpecialFirstMass A B G W is n≤
      F*C^(is.length+1)*(Real.sqrt (1/2))^(adjacentScaleDrop (L::is)) := by
  classical
  let s := prattSpecialFirstMass A B G W is n
  have hs : 0≤s := by
    unfold s prattSpecialFirstMass
    exact Finset.sum_nonneg (fun m _=>mul_nonneg (hW m)
      (pratt_path_mass_nonneg B G W hW is (m*n+1)))
  have Hsecond : s≤F*C^(is.length+1)*((1:ℝ)/2)^(pairedScaleDrop is) := by
    let D := C^is.length*((1:ℝ)/2)^(pairedScaleDrop is)
    have hD : 0≤D := by unfold D; positivity
    have H := (pratt_path_mass_pairing B G W hW C hC hOne hTwo is).1
    calc
      _ ≤ ∑ m∈A.filter (fun m=>G (m*n+1)),W m*D := by
        unfold s prattSpecialFirstMass
        exact Finset.sum_le_sum (fun m hm=>mul_le_mul_of_nonneg_left
          (H (m*n+1) (Finset.mem_filter.mp hm).2) (hW m))
      _ ≤ (F*C)*D := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hFirst n hn) hD
      _ = _ := by unfold D; rw [pow_succ]; ring
  have Hfirst : s≤F*C^(is.length+1)*((1:ℝ)/2)^(pairedScaleDrop (L::is)) := by
    cases is with
    | nil => simpa only [pairedScaleDrop] using Hsecond
    | cons j js =>
        let D := C^js.length*((1:ℝ)/2)^(pairedScaleDrop js)
        have hD : 0≤D := by unfold D; positivity
        have H := (pratt_path_mass_pairing B G W hW C hC hOne hTwo js).1
        have hInner (m : ℕ) :
            prattPathMass B G W (j::js) (m*n+1)≤
              (∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),W h)*D := by
          rw [prattPathMass,Finset.sum_mul]
          exact Finset.sum_le_sum (fun h hh=>mul_le_mul_of_nonneg_left
            (H (h*(m*n+1)+1) (Finset.mem_filter.mp hh).2) (hW h))
        calc
          _ ≤ ∑ m∈A.filter (fun m=>G (m*n+1)),
              W m*((∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),W h)*D) := by
            unfold s prattSpecialFirstMass
            exact Finset.sum_le_sum (fun m _=>mul_le_mul_of_nonneg_left (hInner m) (hW m))
          _ ≤ F*C^2*((1:ℝ)/2)^(L-j)*D := by
            simp_rw [←mul_assoc]
            rw [←Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hFirstPair j n hn) hD
          _ = _ := by unfold D; simp only [List.length_cons,pow_succ,pairedScaleDrop,pow_add]; ring
  let r := Real.sqrt (1/2)
  have HR : r^2=(1/2:ℝ) := Real.sq_sqrt (by norm_num)
  have HP := mul_le_mul Hfirst Hsecond hs (by positivity :
    0≤F*C^(is.length+1)*((1:ℝ)/2)^(pairedScaleDrop (L::is)))
  change s≤F*C^(is.length+1)*r^(adjacentScaleDrop (L::is))
  apply (sq_le_sq₀ hs (by positivity)).mp
  rw [show s^2=s*s by ring]
  refine HP.trans_eq ?_
  rw [mul_pow,show (r^adjacentScaleDrop (L::is))^2=(r^2)^adjacentScaleDrop (L::is) by
    rw [←pow_mul,←pow_mul,Nat.mul_comm]]
  rw [HR,adjacentScaleDrop_pair_sum,List.tail_cons,pow_add,pow_two]
  ring

#print axioms pratt_special_first_descent
end
end Pratt
