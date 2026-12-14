import Suite.PrattResumeAttachBoundedIncidence
import Suite.PrattResumeAttachTupleRealization
import Suite.PrattResumeActualWordLocal

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2200000

/-- The bounded-first attachment concentration for the genuine affine
    prime labels, actual residue-local admitted words, and exact true
    path weights dominated by the charged harmonic weights. The
    remaining hypotheses are deterministic window and first-group mass
    conditions, not pre-established exceptional-set bounds. -/
theorem pratt_attach_bounded_actual_moment (Q Y N j k : ℕ)
    (F E C θ τ K c : ℝ) (I T Bad : Finset ℕ)
    (S : ℕ→Finset (List ℕ)) (exactW : ℕ→List ℕ→ℝ)
    (hQ : Real.exp (10000+Real.exp 2)≤(Q:ℝ))
    (hKQ : 100000*(((j+1)*k+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ))≤Real.log (Q:ℝ))
    (hF : 1≤F) (hE : 1≤E) (hC : 1≤C) (hθ : 0≤θ) (hθ₁ : θ≤1)
    (hSmall : (2048*F*E*C)*θ≤Real.exp (-2))
    (hRate : ((10000*Real.exp 12)*(((j+1)*k+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ)))/
      Real.log (Q:ℝ)≤θ)
    (hτ : 0≤τ) (hτ₂ : τ≤2) (hK : 1≤K) (hc : 0≤c)
    (hY : 3904*Real.log 2≤Real.log (Y:ℝ)) (hYp : 0<Y) (hYQ : Y<Q)
    (hP : prattCutoffModulus Y=pratt_base_modulus (Real.log (Q:ℝ)))
    (hCap : prattScale N≤K*Real.log (Y:ℝ))
    (hI : ∀ i∈I,12 ≤ i ∧ Real.log (Y:ℝ)≤prattScale i ∧ prattScale i≤(F*E^j)*Real.log (Y:ℝ))
    (hT : ∀ i∈T,i ≤ N)
    (hCdom : prattSpecialTVConstant K≤C)
    (hC0 : 0≤prattSpecialTVConstant K)
    (hBad : Bad⊆Finset.range Q)
    (hPrime : ∀ x∈Bad,(Q+1+x).Prime)
    (hSub : ∀ x∈Bad, S x ⊆
      prattSpecialPathWordSet (I.biUnion prattMultiplierIndex)
        (T.biUnion (fun i=>if i ≤ N then prattMultiplierIndex i else ∅)) Nat.Prime j (Q+1+x))
    (hLen : ∀ x∈Bad,∀ w∈S x,w.length=j+1)
    (hPos : ∀ x∈Bad,∀ w∈S x,∀ m∈w,0<m)
    (hWin : ∀ x∈Bad,∀ w∈S x,∀ n ≤ w.length,Q<readPrimePath (Q+1+x) (w.take n) ∧
      readPrimePath (Q+1+x) (w.take n)≤Q*Q ∧ (readPrimePath (Q+1+x) (w.take n)).Prime)
    (hCoeff : ∀ x∈Bad,∀ w∈S x,∀ n ≤ w.length,
      ((primePathForm (w.take n)).1:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧
      ((primePathForm (w.take n)).2:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3))
    (hW : ∀ x∈Bad,∀ w∈S x,0≤exactW x w ∧ exactW x w≤(w.map (fun m : ℕ=>τ/(m:ℝ))).prod)
    (hGroup : ∀ x∈Bad,∀ m,∑ w∈(S x).filter (fun w=>w.head?=m),exactW x w≤c)
    (hMass : ∀ x∈Bad,1/(512*((j+1:ℕ):ℝ)^2)+(k:ℝ)*c≤∑ w∈S x,exactW x w) :
    (Bad.card:ℝ)≤2*(Q:ℝ)*Real.exp (-2*(((j+1)*k:ℕ):ℝ)) := by
  classical
  let P := pratt_base_modulus (Real.log (Q:ℝ))
  let A := I.biUnion prattMultiplierIndex
  let B (i : ℕ) := if i ≤ N then prattMultiplierIndex i else ∅
  let M := T.biUnion B
  let g (w : List ℕ) := w.head?
  let W (w : List ℕ) := (w.map (fun m : ℕ=>τ/(m:ℝ))).prod
  let q (x : ℕ) := Q+1+x
  let f (x : ℕ) : ZMod P := (q x : ZMod P)
  have hW0 (w : List ℕ) : 0≤W w := by
    induction w with
    | nil => simp [W]
    | cons m w ih => exact mul_nonneg (div_nonneg hτ (by positivity)) ih
  have hWP (l : List (List ℕ)) : 0≤(l.map W).prod := by
    induction l with
    | nil => simp
    | cons w l ih => exact mul_nonneg (hW0 w) ih
  have hV : 0≤Real.log (Q:ℝ) := by
    have H := Real.log_le_log (Real.exp_pos _) hQ
    rw [Real.log_exp] at H
    have H' := Real.exp_pos 2
    linarith
  have hA (m : ℕ) (hm : m∈A) : 0<m := by
    obtain ⟨i,hi,hmi⟩:=Finset.mem_biUnion.mp hm
    exact lt_of_lt_of_le (by positivity : 0<2^(2^i:ℕ)) (Finset.mem_Ico.mp hmi).1
  have hM (m : ℕ) (hm : m∈M) : 0<m := by
    obtain ⟨i,hi,hmi⟩:=Finset.mem_biUnion.mp hm
    have hI : m∈prattMultiplierIndex i := by
      unfold B at hmi
      split at hmi
      · exact hmi
      · simp at hmi
    exact lt_of_lt_of_le (by positivity : 0<2^(2^i:ℕ)) (Finset.mem_Ico.mp hI).1
  apply pratt_sum_starting_residues P (pratt_base_modulus_pos _) Bad f
  intro r
  let X := Bad.filter (fun x=> f x=r)
  by_cases hX : X.Nonempty
  · obtain ⟨x₀,hx₀⟩ := hX
    have hx₀' := Finset.mem_filter.mp hx₀
    have hYq (x : ℕ) : Y<q x := by unfold q; omega
    have hq₀ := pratt_prime_cutoff_coprime Y (q x₀) (hPrime _ hx₀'.1) (hYq _)
    let L := prattSpecialPathWordSet A M (fun p=>p.Coprime (prattCutoffModulus Y)) j (q x₀)
    have hSL (x : ℕ) (hx : x∈X) : S x⊆L := by
      have hx' := Finset.mem_filter.mp hx
      have E₀ : Nat.ModEq (prattCutoffModulus Y) (q x) (q x₀) := by
        rw [hP]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (hx'.2.trans hx₀'.2.symm)
      exact (hSub x hx'.1).trans
        ((pratt_prime_special_words_subset_local A M Y j (q x) (hYq _) hM hA).trans
          (by rw [prattSpecialPathWordSet_modEq A M _ j (q x) (q x₀) E₀]))
    have hL : (∑ w∈L,W w)≤(F*E^j)*C^(j+1) := by
      have HH := pratt_actual_special_word_bound I T Y N j (q x₀) (F*E^j) K τ
        (by positivity) hK hτ hτ₂ hY hYp hCap hI hT hq₀
      exact HH.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC0 hCdom _) (by positivity))
    let D := X.biUnion (fun x=>prattDistinctWords g k (S x))
    have hDL : D⊆prattDistinctWords g k L := by
      intro l hl
      obtain ⟨x,hx,hl⟩:=Finset.mem_biUnion.mp hl
      obtain ⟨hlen,hall,hpair⟩:=(pratt_mem_distinct_words g (S x) k l).mp hl
      exact (pratt_mem_distinct_words g L k l).mpr ⟨hlen,fun w hw=>hSL x hx (hall _ hw),hpair⟩
    have hDsum : ∑ l∈D,(l.map W).prod≤((F*E^j)*C^(j+1))^k := by
      have H0 (l : List (List ℕ)) : 0≤(l.map W).prod := by
        induction l with
        | nil => simp
        | cons w l ih => exact mul_nonneg (hW0 w) ih
      exact (Finset.sum_le_sum_of_subset_of_nonneg hDL (fun l _ _=>H0 l)).trans
        ((pratt_distinct_word_moment_upper g W L k (fun w _=>hW0 w)).trans
          (pow_le_pow_left₀ (Finset.sum_nonneg (fun w _=>hW0 w)) hL _))
    let a (l : List (List ℕ)) (i : Fin ((j+1)*k+1)) := (prattAttachDescription j k l i).1
    let b (l : List (List ℕ)) (i : Fin ((j+1)*k+1)) := (prattAttachDescription j k l i).2
    have realized (x : ℕ) (hx : x∈Bad) (l : List (List ℕ)) (hl : l∈prattDistinctWords g k (S x)) :
        (∀ i,0<a l i) ∧ (∀ i,(a l i*(q x)+b l i).Prime) ∧
        (∀ i i',i≠i'→a l i*b l i'≠a l i'*b l i) ∧
        (∀ i,(a l i:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧ (b l i:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3)) := by
      obtain ⟨hlen,hall,hpair⟩:=(pratt_mem_distinct_words g (S x) k l).mp hl
      have H := pratt_attach_description_realized Q (q x) j k l (hPrime x hx) hlen
        (fun w hw=>hLen x hx w (hall w hw)) (fun w hw=>hPos x hx w (hall w hw)) hpair
        (fun w hw=>hWin x hx w (hall w hw))
      exact ⟨H.1,H.2.1,H.2.2,
        pratt_attach_description_coeff Q j k l hV hlen (fun w hw=>hCoeff x hx w (hall w hw))⟩
    have Hd (l : List (List ℕ)) (hl : l∈D) :
        (∀ i,0<a l i) ∧ (∀ i i',i≠i'→a l i*b l i'≠a l i'*b l i) ∧
        (∀ i,(a l i:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧ (b l i:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3)) := by
      obtain ⟨x,hx,hl⟩:=Finset.mem_biUnion.mp hl
      have H := realized x (Finset.mem_filter.mp hx).1 l hl
      exact ⟨H.1,H.2.2.1,H.2.2.2⟩
    have Hinc := pratt_attach_bounded_incidence D Q j k F E C θ a b (fun l=>(l.map W).prod)
      hQ hKQ hF hE hC hθ hθ₁ hSmall hRate
      (fun l _=>hWP l)
      (fun l hl=>(Hd l hl).1) (fun l hl=>(Hd l hl).2.1) (fun l hl=>(Hd l hl).2.2) r X
      ((Finset.filter_subset _ _).trans hBad) hDsum
    have H := Hinc (fun x hx=>by
      have hx' := Finset.mem_filter.mp hx
      exact pratt_realized_distinct_tuple_incidence_lower g (S x) D (exactW x) W _ k
        (1/(512*((j+1:ℕ):ℝ)^2)) c (by positivity) hc (hW x hx'.1)
        (hGroup x hx'.1) (hMass x hx'.1) (fun l hl=>Finset.mem_biUnion.mpr ⟨x,hx,hl⟩)
        (fun l hl=>⟨hx'.2,(realized x hx'.1 l hl).2.1⟩) (fun _ _ w _=>hW0 w))
    change (X.card:ℝ)≤_
    exact H.trans_eq (by ring)
  · change (X.card:ℝ)≤_
    rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    simp
    positivity

#print axioms pratt_attach_bounded_actual_moment
end
end Pratt
