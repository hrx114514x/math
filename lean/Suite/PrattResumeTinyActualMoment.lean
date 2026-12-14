import Suite.PrattResumeTinyRateSum
import Suite.PrattResumeTinyTrieForms
import Suite.PrattResumeTinyWordAdmissible
import Suite.PrattResumeAffineIncidence
import Suite.PrattResumeResidueCounting
import Suite.PrattResumeDistinctTupleBounds

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual second-frontier high-moment concentration. The hypotheses
    contain only deterministic window, path-length and first-group
    bounds. No exceptional-set concentration is assumed. The conclusion
    has the exact manuscript's exp(-U k) scale. -/
theorem pratt_tiny_actual_moment (Q Y N n k h : ℕ)
    (F τ rate a c : ℝ) (I Bad : Finset ℕ)
    (S : ℕ→Finset (List ℕ)) (front : ℕ→ℕ→Bool)
    (exactW : ℕ→List ℕ→ℝ)
    (hQ : Real.exp (10000+Real.exp 2)≤(Q:ℝ))
    (hk : 0<k) (ha : 0<a) (hc : 0≤c)
    (hF : 1≤F) (hτ : 0≤τ) (hτ₂ : τ≤2)
    (hY : 3904*Real.log 2≤Real.log (Y:ℝ)) (hYp : 0<Y) (hYQ : Y<Q)
    (hP : prattCutoffModulus Y=pratt_base_modulus (Real.log (Q:ℝ)))
    (hI : ∀ i∈I,i ≤ N)
    (hRate : 0≤rate) (hRate₁ : rate≤1)
    (hTheta : 4*prattTVConstant F*rate≤1/2)
    (hTheta' : 4*prattTVConstant F*rate≤Real.exp (-5/a))
    (hTail : a*Real.log (Real.log (Q:ℝ))≤h)
    (hSieve : 100000*((n*k+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ))≤Real.log (Q:ℝ))
    (hMaxRate : ((10000*Real.exp 12)*((n*k+1:ℕ):ℝ)*Real.log (Real.log (Q:ℝ)))/
      Real.log (Q:ℝ)≤rate)
    (hPrefactor :
      (4*Real.log (Q:ℝ))^k*(k.factorial:ℝ)*((prattScale N/prattScale 0)^(1/4:ℝ))^(2*k)
        ≤Real.exp (4*Real.log (Real.log (Q:ℝ))*k))
    (hBad : Bad⊆Finset.range Q)
    (hPrime : ∀ x∈Bad,(Q+1+x).Prime ∧ Q+1+x≤Q*Q)
    (hLen : ∀ x∈Bad,∀ w∈S x,w.length≤n ∧ w≠[] ∧ h≤w.length)
    (hFront : ∀ x∈Bad,∀ w∈S x,∃ r,
      prattTinyWordFirst (front x) (Q+1+x) (w.take (w.length-h))=some r)
    (hPos : ∀ x∈Bad,∀ w∈S x,∀ m∈w,0<m)
    (hMult : ∀ x∈Bad,∀ w∈S x,∀ m∈w,m∈I.biUnion
      (fun i=>if prattScale i≤F*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅))
    (hWin : ∀ x∈Bad,∀ w∈S x,∀ t ≤ w.length,Q<readPrimePath (Q+1+x) (w.take t) ∧
      readPrimePath (Q+1+x) (w.take t)≤Q*Q ∧ (readPrimePath (Q+1+x) (w.take t)).Prime)
    (hCoeff : ∀ x∈Bad,∀ w∈S x,∀ t ≤ w.length,
      ((primePathForm (w.take t)).1:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3) ∧
      ((primePathForm (w.take t)).2:ℝ)≤Real.exp ((Real.log (Q:ℝ))^3))
    (hW : ∀ x∈Bad,∀ w∈S x,0≤exactW x w ∧ exactW x w≤(w.map (fun m : ℕ=>τ/(m:ℝ))).prod)
    (hGroup : ∀ x∈Bad,∀ r,∑ w∈(S x).filter (fun w=>prattTinyWordFirst (front x) (Q+1+x) w=r),
      exactW x w≤c)
    (hMass : ∀ x∈Bad,1/(4*Real.log (Q:ℝ))+(k:ℝ)*c≤∑ w∈S x,exactW x w) :
    (Bad.card:ℝ)≤4*(Q:ℝ)*Real.exp (-Real.log (Real.log (Q:ℝ))*k) := by
  classical
  let L := Real.log (Q:ℝ)
  let U := Real.log L
  let P := pratt_base_modulus L
  let q (x : ℕ) := Q+1+x
  let f (x : ℕ) : ZMod P := (q x : ZMod P)
  let g (x : ℕ) (w : List ℕ) := prattTinyWordFirst (front x) (q x) w
  let T (l : List (List ℕ)) := prattBuildTrie n l.toFinset
  let j (l : List (List ℕ)) := (T l).shape.nodes
  let K (l : List (List ℕ)) := (T l).prefixWords.card+1
  let aF (l : List (List ℕ)) (i : Fin (K l)) := (primePathForm (prattTinyTreePrefix (T l) i)).1
  let bF (l : List (List ℕ)) (i : Fin (K l)) := (primePathForm (prattTinyTreePrefix (T l) i)).2
  let W (w : List ℕ) := (w.map (fun m : ℕ=>τ/(m:ℝ))).prod
  let V (l : List (List ℕ)) := (l.map W).prod
  let B (i : ℕ) := if prattScale i≤F*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅
  let C := prattTVConstant F
  let D := (prattScale N/prattScale 0)^(1/4:ℝ)
  have hLge : 1≤L := by
    have H := Real.log_le_log (Real.exp_pos _) hQ
    rw [Real.log_exp] at H
    have H' := Real.exp_pos 2
    change _≤L at H
    linarith
  have hLp : 0<L := by linarith
  have hU : 0≤U := Real.log_nonneg hLge
  have hC : 0≤C := by
    have H := (pratt_local_path_rates_explicit Y F τ hY hYp hF hτ hτ₂).1
    unfold C prattTVConstant
    exact mul_nonneg H.le (div_nonneg (by norm_num) (sub_nonneg.mpr prattDescentBase_lt_one.le))
  have hD : 0≤D := Real.rpow_nonneg (div_nonneg (prattScale_pos _).le (prattScale_pos _).le) _
  have hW0 (w : List ℕ) : 0≤W w := by
    induction w with
    | nil => simp [W]
    | cons m w ih => exact mul_nonneg (div_nonneg hτ (by positivity)) ih
  have hV0 (l : List (List ℕ)) : 0≤V l := by
    induction l with
    | nil => simp [V]
    | cons w l ih => exact mul_nonneg (hW0 _) ih
  have hYq (x : ℕ) : Y<q x := by unfold q; omega
  have info (x : ℕ) (hx : x∈Bad) (l : List (List ℕ)) (hl : l∈prattDistinctWords (g x) k (S x)) :
      (T l).rootWords=l.toFinset ∧ (T l).leafWords=l.toFinset ∧ (T l).shape.leaves=k ∧
      h*k≤j l ∧ j l≤n*k ∧ K l=j l+1 := by
    have Hf (w : List ℕ) (hw : w∈S x) : ∃ r,g x w=some r := by
      obtain ⟨r,hr⟩ := hFront x hx w hw
      exact ⟨r,pratt_tiny_first_prefix (front x) (q x) r _ _ (List.take_prefix _ _) hr⟩
    have H := pratt_tiny_tuple_canonical_shape (front x) (q x) n k (S x) l hl hk
      (fun w hw=>(hLen x hx w hw).1) (fun w hw=>(hLen x hx w hw).2.1) Hf
    have H' := pratt_tiny_canonical_size_bounds (front x) (q x) n k h (S x) l hl hk
      (fun w hw=>(hLen x hx w hw).1) (fun w hw=>(hLen x hx w hw).2.1)
      (fun w hw=>(hLen x hx w hw).2.2) (hFront x hx)
    have Hne : T l≠.empty := by
      intro E
      have HH := H.2.1
      change (T l).shape.leaves=k at HH
      simp [E,PrattLabelledForest.shape,PlaneForest.leaves] at HH
      omega
    have Hleaf := H.1
    change (T l).rootWords=l.toFinset at Hleaf
    rw [PrattLabelledForest.rootWords,if_neg Hne] at Hleaf
    have Hk := H.2.2
    change (T l).prefixWords.card=j l at Hk
    exact ⟨H.1,Hleaf,H.2.1,H'.1,H'.2.1,by unfold K; rw [Hk]⟩
  have realized (x : ℕ) (hx : x∈Bad) (l : List (List ℕ)) (hl : l∈prattDistinctWords (g x) k (S x)) :
      (∀ i,0<aF l i) ∧ (∀ i,(aF l i*(q x)+bF l i).Prime) ∧
      (∀ i i',i≠i'→aF l i*bF l i'≠aF l i'*bF l i) ∧
      (∀ i,(aF l i:ℝ)≤Real.exp (L^3) ∧ (bF l i:ℝ)≤Real.exp (L^3)) := by
    have HL := (info x hx l hl).2.1
    have H := (pratt_mem_distinct_words _ _ _ _).mp hl
    have HS (w : List ℕ) (hw : w∈(T l).leafWords) : w∈S x :=
      H.2.1 _ (List.mem_toFinset.mp (HL ▸ hw))
    exact pratt_tiny_tree_affine_realized Q (q x) (T l) (hPrime x hx).1
      (by unfold q; omega) (hPrime x hx).2
      (fun w hw=>hPos x hx w (HS w hw)) (fun w hw=>hWin x hx w (HS w hw))
      hLp.le (fun w hw=>hCoeff x hx w (HS w hw))
  apply pratt_sum_starting_residues P (pratt_base_modulus_pos _) Bad f
  intro r
  let X := Bad.filter (fun x=>f x=r)
  by_cases hX : X.Nonempty
  · obtain ⟨x₀,hx₀⟩ := hX
    have hx₀' := Finset.mem_filter.mp hx₀
    let A := X.biUnion (fun x=>prattDistinctWords (g x) k (S x))
    let J := A.image j
    let R (l : List (List ℕ)) := ((10000*Real.exp 12)*(K l:ℝ)*U)/L
    have hA (l : List (List ℕ)) (hl : l∈A) :
        ((T l).rootWords=l.toFinset ∧ (T l).leafWords=l.toFinset ∧ (T l).shape.leaves=k ∧
          h*k≤j l ∧ j l≤n*k ∧ K l=j l+1) ∧
        (∀ i,0<aF l i) ∧ (∀ i i',i≠i'→aF l i*bF l i'≠aF l i'*bF l i) ∧
        (∀ i,(aF l i:ℝ)≤Real.exp (L^3) ∧ (bF l i:ℝ)≤Real.exp (L^3)) := by
      obtain ⟨x,hx,hw⟩:=Finset.mem_biUnion.mp hl
      have H := realized x (Finset.mem_filter.mp hx).1 l hw
      exact ⟨info x (Finset.mem_filter.mp hx).1 l hw,H.1,H.2.2.1,H.2.2.2⟩
    have hA' (l : List (List ℕ)) (hl : l∈A) : K l≤n*k+1 := by
      have HS := (hA l hl).1.2.2.2.2
      rw [HS.2]
      exact Nat.add_le_add_right HS.1 _
    have hA₀ (l : List (List ℕ)) (hl : l∈A) : 100000*(K l:ℝ)*U≤L :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hA' l hl) (by norm_num : 0≤(100000:ℝ))) hU).trans hSieve
    have hR (l : List (List ℕ)) (hl : l∈A) : 0≤R l ∧ R l≤rate := by
      refine ⟨by unfold R; positivity,?_⟩
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hA' l hl) (by positivity : 0≤10000*Real.exp 12)) hU) hLp.le).trans hMaxRate
    have hCount (l : List (List ℕ)) (hl : l∈A) : l.length=k ∧ l.Nodup := by
      obtain ⟨x,hx,hw⟩:=Finset.mem_biUnion.mp hl
      have H := (pratt_mem_distinct_words _ _ _ _).mp hw
      exact ⟨H.1,H.2.2.imp (fun h E=>h (congrArg (g x) E))⟩
    have hDec (l : List (List ℕ)) (hl : l∈A) :
        T l∈prattDecoratedShape (I.biUnion B) (fun p=>p.Coprime (prattCutoffModulus Y))
          (fun m a=>(m*a+1)%(prattCutoffModulus Y)) (T l).shape (q x₀%(prattCutoffModulus Y)) := by
      obtain ⟨x,hx,hw⟩:=Finset.mem_biUnion.mp hl
      have hx' := Finset.mem_filter.mp hx
      have HT := (info x hx'.1 l hw).1
      have HG := (pratt_mem_distinct_words _ _ _ _).mp hw
      have EM : Nat.ModEq (prattCutoffModulus Y) (q x) (q x₀) := by
        rw [hP]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (hx'.2.trans hx₀'.2.symm)
      apply pratt_trie_valid_decoration
      intro w hwt
      have hwS := HG.2.1 w (List.mem_toFinset.mp (HT ▸ hwt))
      rw [←show q x%(prattCutoffModulus Y)=q x₀%(prattCutoffModulus Y) from EM]
      exact pratt_actual_tiny_residue_word_admissible Y _ (q x) w (hMult x hx'.1 w hwS)
        (fun t ht=>by have H := hWin x hx'.1 w hwS t ht; exact ⟨hYQ.trans H.1,H.2.2⟩)
    have Hinc := pratt_affine_weighted_incidence A Q K aF bF V hQ
      (fun _ _=>Nat.succ_pos _) hA₀ (fun l _=>hV0 l) (fun l hl=>(hA l hl).2.1)
      (fun l hl=>(hA l hl).2.2.1) (fun l hl=>(hA l hl).2.2.2)
      r X ((Finset.filter_subset _ _).trans hBad) ((1/(4*L))^k) (by positivity)
    have HC := Hinc (fun x hx=>by
      have hx' := Finset.mem_filter.mp hx
      exact pratt_realized_distinct_tuple_incidence_lower (g x) (S x) A (exactW x) W _ k
        (1/(4*L)) c (by positivity) hc (hW x hx'.1)
        (hGroup x hx'.1) (hMass x hx'.1) (fun l hl=>Finset.mem_biUnion.mpr ⟨x,hx,hl⟩)
        (fun l hl=>⟨hx'.2,(realized x hx'.1 l hl).2.1⟩) (fun _ _ w _=>hW0 w))
    have HS := pratt_tiny_local_charged_rate_sum Y F τ rate hF hτ hτ₂ hY hYp I N n k (q x₀) hI A J R
      hRate hRate₁ (pratt_prime_cutoff_coprime Y (q x₀) (hPrime x₀ hx₀'.1).1 (hYq _))
      hR (fun l hl=>(hCount l hl).1) (fun l hl=>(hCount l hl).2) (fun l hl=>(hA l hl).1.1)
      (fun l hl=>⟨Finset.mem_image_of_mem _ hl,(hA l hl).1.2.2.1⟩) hDec
    let Q' := (Q:ℝ)/(P:ℝ)
    have HQ' : 0≤Q' := div_nonneg (by positivity) (by positivity)
    have HM : (X.card:ℝ)*(1/(4*L))^k≤2*Q'*((k.factorial:ℝ)*D^(2*k))*∑ b∈J,(4*C*rate)^b := by
      change _ ≤ 2*Q'*(∑ l∈A,V l*(R l)^(K l)) at HC
      refine HC.trans ?_
      rw [show 2*Q'*((k.factorial:ℝ)*D^(2*k))*∑ b∈J,(4*C*rate)^b =
          (2*Q')*(((k.factorial:ℝ)*D^(2*k))*∑ b∈J,(4*C*rate)^b) by ring]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) HQ')
      refine (le_of_eq (Finset.sum_congr rfl (fun l hl=>?_))).trans HS
      rw [(hA l hl).1.2.2.2.2.2]
    have HJ (b : ℕ) (hb : b∈J) : a*U*k≤(b:ℝ) := by
      obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hb
      have H := (hA l hl).1.2.2.2.1
      push_cast at *
      exact (mul_le_mul_of_nonneg_right hTail (by positivity)).trans (by exact_mod_cast H)
    have HF := pratt_tiny_moment_charge (X.card:ℝ) Q' C rate D L U a k J HQ' hC hRate hD hLp hU ha
      hTheta hTheta' HJ hPrefactor HM
    change (X.card:ℝ)≤_
    exact HF.trans_eq (by unfold Q'; ring)
  · change (X.card:ℝ)≤_
    rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    simp
    positivity

#print axioms pratt_tiny_actual_moment
end
end Pratt
