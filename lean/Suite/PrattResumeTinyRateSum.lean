import Suite.PrattResumeTinyChargedMass
import Suite.PrattResumeTinyMomentArithmetic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

theorem pratt_tiny_local_charged_rate_sum (Y : ℕ) (F τ rate : ℝ)
    (hF : 1≤F) (hτ : 0≤τ) (hτ₂ : τ≤2)
    (hY : 3904*Real.log 2≤Real.log (Y:ℝ)) (hYp : 0<Y)
    (I : Finset ℕ) (N n k q : ℕ) (hI : ∀ i∈I,i ≤ N)
    (D : Finset (List (List ℕ))) (J : Finset ℕ)
    (r : List (List ℕ)→ℝ) (hrate : 0≤rate) (hrate₁ : rate≤1) (hq : q.Coprime (prattCutoffModulus Y))
    (hR : ∀ l∈D,0≤r l ∧ r l≤rate)
    (hL : ∀ l∈D,l.length=k)
    (hN : ∀ l∈D,l.Nodup)
    (hW : ∀ l∈D,(prattBuildTrie n l.toFinset).rootWords=l.toFinset)
    (hShape : ∀ l∈D,
      (prattBuildTrie n l.toFinset).shape.nodes∈J ∧ (prattBuildTrie n l.toFinset).shape.leaves=k)
    (hDec : ∀ l∈D,
      let P := prattCutoffModulus Y
      let B (i : ℕ) := if prattScale i≤F*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅
      let d := prattBuildTrie n l.toFinset
      d∈prattDecoratedShape (I.biUnion B) (fun p=>p.Coprime P) (fun m a=>(m*a+1)%P)
        d.shape (q%P)) :
    ∑ l∈D,(l.map (fun z : List ℕ=>(z.map (fun m : ℕ=>τ/(m:ℝ))).prod)).prod *
      (r l)^((prattBuildTrie n l.toFinset).shape.nodes+1) ≤
      ((k.factorial:ℝ)*((prattScale N/prattScale 0)^(1/4:ℝ))^(2*k))*
        ∑ j∈J,(4*prattTVConstant F*rate)^j := by
  classical
  let U := (prattScale N/prattScale 0)^(1/4:ℝ)
  let C := prattTVConstant F
  let j (l : List (List ℕ)) := (prattBuildTrie n l.toFinset).shape.nodes
  let W (z : List ℕ) := (z.map (fun m : ℕ=>τ/(m:ℝ))).prod
  let V (l : List (List ℕ)) := (l.map W).prod
  have hC : 0≤C := by
    have H := (pratt_local_path_rates_explicit Y F τ hY hYp hF hτ hτ₂).1
    unfold C prattTVConstant
    exact mul_nonneg H.le (div_nonneg (by norm_num) (sub_nonneg.mpr prattDescentBase_lt_one.le))
  have hU : 0≤U := Real.rpow_nonneg (div_nonneg (prattScale_pos _).le (prattScale_pos _).le) _
  have hW0 (z : List ℕ) : 0≤W z := by
    induction z with
    | nil => simp [W]
    | cons m z ih => exact mul_nonneg (div_nonneg hτ (by positivity)) ih
  have hV0 (l : List (List ℕ)) : 0≤V l := by
    induction l with
    | nil => simp [V]
    | cons z l ih => exact mul_nonneg (hW0 z) ih
  change (∑ l∈D,V l*(r l)^(j l+1))≤((k.factorial:ℝ)*U^(2*k))*∑ b∈J,(4*C*rate)^b
  rw [←Finset.sum_fiberwise_of_maps_to
    (show ∀ l∈D,j l∈J from fun l hl=>(hShape l hl).1),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  let D₀ := D.filter (fun l=>j l=b)
  have HF : ∀ l∈D₀,l∈D := fun l hl=>(Finset.mem_filter.mp hl).1
  have Hmass := pratt_tiny_actual_tuple_harmonic_sum Y F τ hF hτ hτ₂ hY hYp I N n b k q hI D₀ hq
    (fun l hl=>hL l (HF l hl)) (fun l hl=>hN l (HF l hl)) (fun l hl=>hW l (HF l hl))
    (fun l hl=>⟨(Finset.mem_filter.mp hl).2,(hShape l (HF l hl)).2⟩) (fun l hl=>hDec l (HF l hl))
  change (∑ l∈D₀,V l*(r l)^(j l+1))≤_
  calc
    _ ≤ ∑ l∈D₀,V l*rate^(b+1) := by
      apply Finset.sum_le_sum
      intro l hl
      have H := hR l (HF l hl)
      rw [(Finset.mem_filter.mp hl).2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ H.1 H.2 _) (hV0 l)
    _ = (∑ l∈D₀,V l)*rate^(b+1) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((k.factorial:ℝ)*((4:ℝ)^b*C^b*U^(2*k)))*rate^(b+1) :=
      mul_le_mul_of_nonneg_right Hmass (pow_nonneg hrate _)
    _ ≤ _ := pratt_tiny_charged_rate_arithmetic C rate U b k hC hrate hrate₁ hU

#print axioms pratt_tiny_local_charged_rate_sum
end
end Pratt
