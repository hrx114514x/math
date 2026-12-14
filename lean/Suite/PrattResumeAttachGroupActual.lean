import Suite.PrattResumeAttachExactGroup
import Suite.PrattResumeTinyEarlyMain

namespace Pratt
open scoped BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

def prattEarlyWord (b : ℝ) (h : ℕ→ℕ) (r : ℕ) (w : List ℕ) : Prop :=
  (prattTinyBefore b r w ∨ prattTinyAfterEarly b r (h r) w) ∧
    ∀ i ≤ w.length, (readPrimePath r (w.take i)).Prime

theorem pratt_attach_group_actual (b τ : ℝ) (hb : 0≤b) (hτ : 0≤τ) (L : ℝ) (hL : 0<L)
    (h : ℕ→ℕ) (q m : ℕ) (hm : 0<m) (hBig : L^b<(m:ℝ))
    (hrL : Real.log ((m*q+1:ℕ):ℝ)≤2*L)
    (S : Finset (List ℕ))
    (hEarly : ∀ w∈S,w.head?=some m → prattEarlyWord b h (m*q+1) w.tail)
    (hA : ∀ Before After : Finset (List ℕ),
      (∀ w∈Before,prattTinyBefore b (m*q+1) w ∧
        ∀ i ≤ w.length,(readPrimePath (m*q+1) (w.take i)).Prime) →
      (∀ w∈After,prattTinyAfterEarly b (m*q+1) (h (m*q+1)) w ∧
        ∀ i ≤ w.length,(readPrimePath (m*q+1) (w.take i)).Prime) →
      (∑ w∈Before,prattTinyWeight τ (m*q+1) w)+(∑ w∈After,prattTinyWeight τ (m*q+1) w)≤
        (Real.log ((m*q+1:ℕ):ℝ))^(1/4:ℝ)) :
    ∑ w∈S.filter (fun w=>w.head?=some m),prattAttachTrueWeight q τ w≤2*L^(1/4-b:ℝ) := by
  classical
  let r := m*q+1
  let R := (S.filter fun w=>w.head?=some m).image List.tail
  let B := R.filter (prattTinyBefore b r)
  let A := R.filter (fun w=>¬prattTinyBefore b r w)
  have hR (w : List ℕ) (hw : w∈R) : prattEarlyWord b h r w := by
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hw
    obtain ⟨hzS,hzh⟩:=Finset.mem_filter.mp hz
    exact hEarly z hzS hzh
  have HA := hA B A
    (fun w hw=>⟨(Finset.mem_filter.mp hw).2,(hR w (Finset.mem_filter.mp hw).1).2⟩)
    (fun w hw=>by
      obtain ⟨hwR,hn⟩:=Finset.mem_filter.mp hw
      exact ⟨(hR w hwR).1.resolve_left hn,(hR w hwR).2⟩)
  have HE : ∑ w∈R,prattAttachSuffixWeight r τ w≤(Real.log (r:ℝ))^(1/4:ℝ) := by
    change ∑ w∈R,prattTinyWeight τ r w≤_
    rw [←Finset.sum_filter_add_sum_filter_not R (prattTinyBefore b r) (prattTinyWeight τ r)]
    exact HA
  apply (pratt_attach_first_group_bound q m τ _ hτ hm S R
    (fun w hw he=>Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw,he⟩)) HE).trans
  have hrp : 0≤Real.log (r:ℝ) := Real.log_nonneg (by exact_mod_cast show 1≤r by unfold r; omega)
  have hR' := Real.rpow_le_rpow hrp hrL (by norm_num : (0:ℝ)≤1/4)
  have H₂ : (2:ℝ)^(1/4:ℝ)≤2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (1:ℝ)/4≤1)
  rw [Real.mul_rpow (by norm_num) hL.le] at hR'
  calc
    _ ≤ (2*L^(1/4:ℝ))/(m:ℝ) := div_le_div_of_nonneg_right
      (hR'.trans (mul_le_mul_of_nonneg_right H₂ (by positivity))) (by positivity)
    _ ≤ (2*L^(1/4:ℝ))/(L^b) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hBig.le
    _ = _ := by rw [mul_div_assoc,←Real.rpow_sub hL]

#print axioms pratt_attach_group_actual
end
end Pratt
