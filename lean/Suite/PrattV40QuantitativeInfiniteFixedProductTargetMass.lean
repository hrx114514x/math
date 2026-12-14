import Suite.PrattV40QuantitativeSourceActualFixedProductMass
import Suite.PrattV40QuantitativeInfiniteActualGeometricGain

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

def sourceInfiniteEndpoint :
    (n : ℕ)→(b : SourceInfiniteState)→SourceInfiniteHistory n b→SourceInfiniteState
  | 0,b,_ => b
  | n+1,_,t => sourceInfiniteEndpoint n t.1.next t.2

theorem source_infinite_project_restrict_endpoint {P : Finset ℕ} (hP : ∀ p∈P,p.Prime) :
    ∀ n b (t : SourceInfiniteHistory n b) (H : sourceWordSmooth P (sourceInfiniteWord n b t)),
      smoothHistoryEndpoint hP n (sourceInfiniteAtCutoff hP b)
        (sourceInfiniteHistory_project hP n b (sourceInfiniteRestrict P n b t H)) =
      sourceInfiniteAtCutoff hP (sourceInfiniteEndpoint n b t) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro b t H
    let u : {u : SourceInfiniteChoice b // u.m.primeFactors⊆P} := ⟨t.1,H _ List.mem_cons_self⟩
    let t' := sourceInfiniteRestrict P n t.1.next t.2 (fun m hm=>H m (List.mem_cons_of_mem _ hm))
    change smoothHistoryEndpoint hP n (smoothChoiceNext (sourceInfiniteChoice_project hP b u))
      ((sourceInfiniteChoice_project_next hP b u).symm ▸ sourceInfiniteHistory_project hP n t.1.next t') = _
    have HT {a a' : Pratt.PrattFKLState P} (e : a=a') (q : SmoothHistory P hP n a') :
        smoothHistoryEndpoint hP n a (e.symm ▸ q)=smoothHistoryEndpoint hP n a' q := by
      cases e
      rfl
    exact (HT (sourceInfiniteChoice_project_next hP b u) _).trans (ih _ _ _)

def sourceInfiniteDigit (b : SourceInfiniteState) (p : SourcePrimeIndex) : ℕ :=
  ((b p:ZMod p.val)).val

/-- Literal fixed-product endpoint probability bound from the decoding
lemma on all prime coordinates. It includes arbitrary squarefree target
moduli via their prime factors. -/
theorem source_infinite_fixed_product_target_mass (T : Finset ℕ) (hT : ∀ p∈T,p.Prime)
    (M : ℕ) (hM : 0<M) (n : ℕ) (b : SourceInfiniteState) (v : ℕ→ℕ) :
    (∑' t : SourceInfiniteHistory n b,
      if Pratt.wordMultiplier (sourceInfiniteWord n b t)=M ∧
        (∀ p : T, sourceInfiniteDigit (sourceInfiniteEndpoint n b t) ⟨p.val,hT p.val p.property⟩
          ≡ v p.val [MOD p.val])
      then sourceInfiniteWordProbability (sourceInfiniteWord n b t) else 0) ≤
      ENNReal.ofReal (((M:ℝ)/(∏ p∈T,p:ℕ)+1)*(supportRadical M:ℝ)/M) := by
  let P := insert 2 (T∪M.primeFactors)
  have hP (p : ℕ) (hp : p∈P) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact Nat.prime_two
    · exact (Finset.mem_union.mp hp).elim (hT p) Nat.prime_of_mem_primeFactors
  have h2 : 2∈P := Finset.mem_insert_self _ _
  have hTP : T⊆P := fun p hp=>Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
  let E (t : SourceInfiniteHistory n b) :=
      Pratt.wordMultiplier (sourceInfiniteWord n b t)=M ∧
        (∀ p : T, sourceInfiniteDigit (sourceInfiniteEndpoint n b t) ⟨p.val,hT p.val p.property⟩
          ≡ v p.val [MOD p.val])
  let w (t : SourceInfiniteHistory n b) := sourceInfiniteWordProbability (sourceInfiniteWord n b t)
  change (∑' t,if E t then w t else 0)≤_
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  let W := F.filter E
  have HS (t : W) : sourceWordSmooth P (sourceInfiniteWord n b t.val) := by
    intro m hm p hp
    have he := ((Finset.mem_filter.mp t.property).2).1
    have H : (sourceInfiniteWord n b t.val).prod = M := he
    have hd : p∣M := H ▸ (dvd_trans (Nat.dvd_of_mem_primeFactors hp) (List.dvd_prod hm))
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hd,hM.ne'⟩))
  let f₀ (t : W) := sourceInfiniteRestrict P n b t.val (HS t)
  have hI₀ : Function.Injective f₀ := by
    intro t u he
    apply Subtype.ext
    have H := congrArg (sourceInfiniteForget n b) he
    simpa only [f₀,sourceInfiniteForget_restrict] using H
  let f (t : W) := sourceInfiniteHistory_project hP n b (f₀ t)
  have hI : Function.Injective f := (sourceInfiniteHistory_project_injective hP n b).comp hI₀
  let a := sourceInfiniteAtCutoff hP b
  let V := Finset.univ.image f
  have hWord (t : W) : smoothHistoryWord hP n a (f t)=sourceInfiniteWord n b t.val :=
    (sourceInfiniteHistory_project_word hP n b (f₀ t)).trans (sourceInfiniteRestrict_word P n b t.val (HS t))
  have hBound := source_actual_smooth_fixed_product_mass hP h2 T hTP M hM n a v V (by
    intro x hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
    rw [hWord]
    exact ((Finset.mem_filter.mp t.property).2).1) (by
    intro x hx p hp
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
    have he := source_infinite_project_restrict_endpoint hP n b t.val (HS t)
    change smoothHistoryEndpoint hP n a (f t)=_ at he
    rw [he]
    exact ((Finset.mem_filter.mp t.property).2).2 ⟨p.val,hp⟩)
  calc
    _ = ∑ t∈W,w t := (Finset.sum_filter _ _).symm
    _ = ∑ t : W,w t.val := (Finset.sum_coe_sort _ _).symm
    _ = ∑ t : W,smoothHistoryWeight hP n a (f t) := Finset.sum_congr rfl (fun t _=>by
      rw [smoothHistoryWeight_eq_reciprocal,hWord]
      rfl)
    _ = ∑ t∈V,smoothHistoryWeight hP n a t := by
      unfold V
      rw [Finset.sum_image (fun u _ v _ he=>hI he)]
    _ ≤ _ := hBound

/-- Probability of an exact admissible multiplier word, the source's
radical bound on the genuine all-prime history law. -/
theorem source_infinite_fixed_word_mass (n : ℕ) (b : SourceInfiniteState) (w : List ℕ)
    (hM : 0<Pratt.wordMultiplier w) :
    (∑' t : SourceInfiniteHistory n b,if sourceInfiniteWord n b t=w
      then sourceInfiniteWordProbability (sourceInfiniteWord n b t) else 0) ≤
      ENNReal.ofReal ((supportRadical (Pratt.wordMultiplier w):ℝ)/(Pratt.wordMultiplier w:ℝ)) := by
  let M := Pratt.wordMultiplier w
  let P := insert 2 M.primeFactors
  have hP (p : ℕ) (hp : p∈P) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hp
  let E (t : SourceInfiniteHistory n b) := sourceInfiniteWord n b t=w
  let weight (t : SourceInfiniteHistory n b) := sourceInfiniteWordProbability (sourceInfiniteWord n b t)
  change (∑' t,if E t then weight t else 0)≤_
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  let W := F.filter E
  have HS (t : W) : sourceWordSmooth P (sourceInfiniteWord n b t.val) := by
    intro m hm p hp
    have he : sourceInfiniteWord n b t.val = w := (Finset.mem_filter.mp t.property).2
    have H : (sourceInfiniteWord n b t.val).prod = M := congrArg List.prod he
    have hd : p∣M := H ▸ (dvd_trans (Nat.dvd_of_mem_primeFactors hp) (List.dvd_prod hm))
    exact Finset.mem_insert_of_mem
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hd,hM.ne'⟩)
  let f₀ (t : W) := sourceInfiniteRestrict P n b t.val (HS t)
  have hI₀ : Function.Injective f₀ := by
    intro t u he
    apply Subtype.ext
    have H := congrArg (sourceInfiniteForget n b) he
    simpa only [f₀,sourceInfiniteForget_restrict] using H
  let f (t : W) := sourceInfiniteHistory_project hP n b (f₀ t)
  have hI : Function.Injective f := (sourceInfiniteHistory_project_injective hP n b).comp hI₀
  let a := sourceInfiniteAtCutoff hP b
  let V := Finset.univ.image f
  have hWord (t : W) : smoothHistoryWord hP n a (f t)=sourceInfiniteWord n b t.val :=
    (sourceInfiniteHistory_project_word hP n b (f₀ t)).trans (sourceInfiniteRestrict_word P n b t.val (HS t))
  have hBound := source_actual_smooth_fixed_word_mass hP n a w hM V (by
    intro x hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
    rw [hWord]
    exact (Finset.mem_filter.mp t.property).2)
  calc
    _ = ∑ t∈W,weight t := (Finset.sum_filter _ _).symm
    _ = ∑ t : W,weight t.val := (Finset.sum_coe_sort _ _).symm
    _ = ∑ t : W,smoothHistoryWeight hP n a (f t) := Finset.sum_congr rfl (fun t _=>by
      rw [smoothHistoryWeight_eq_reciprocal,hWord]
      rfl)
    _ = ∑ t∈V,smoothHistoryWeight hP n a t := by
      unfold V
      rw [Finset.sum_image (fun u _ v _ he=>hI he)]
    _ ≤ _ := hBound

theorem source_infinite_word_pos :
    ∀ n b (t : SourceInfiniteHistory n b),∀ m∈sourceInfiniteWord n b t,0<m := by
  intro n
  induction n with
  | zero => simp [sourceInfiniteWord]
  | succ n ih =>
    intro b t m hm
    rcases List.mem_cons.mp hm with h|h
    · exact h ▸ t.1.pos
    · exact ih _ _ _ h

/-- The same start, product, and affine offset determine one word,
even on the complete all-prime history space. -/
theorem source_infinite_word_decode (n k : ℕ) (b : SourceInfiniteState)
    (t : SourceInfiniteHistory n b) (u : SourceInfiniteHistory k b)
    (hProd : Pratt.wordMultiplier (sourceInfiniteWord n b t)=Pratt.wordMultiplier (sourceInfiniteWord k b u))
    (hOff : Pratt.wordOffset (sourceInfiniteWord n b t)=Pratt.wordOffset (sourceInfiniteWord k b u)) :
    sourceInfiniteWord n b t=sourceInfiniteWord k b u := by
  let M := Pratt.wordMultiplier (sourceInfiniteWord n b t)
  let P := insert 2 M.primeFactors
  have hP (p : ℕ) (hp : p∈P) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hp
  have h2 : 2∈P := Finset.mem_insert_self _ _
  have hM : 0<M := source_nat_prod_pos _ (source_infinite_word_pos n b t)
  have H (w : List ℕ) (hw : Pratt.wordMultiplier w=M) : sourceWordSmooth P w := by
    intro m hm p hp
    have hW : w.prod=M := hw
    have hd : p∣M := hW ▸ (dvd_trans (Nat.dvd_of_mem_primeFactors hp) (List.dvd_prod hm))
    exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hd,hM.ne'⟩)
  let t' := sourceInfiniteRestrict P n b t (H _ rfl)
  let u' := sourceInfiniteRestrict P k b u (H _ hProd.symm)
  let T := sourceInfiniteHistory_project hP n b t'
  let U := sourceInfiniteHistory_project hP k b u'
  have HT : smoothHistoryWord hP n (sourceInfiniteAtCutoff hP b) T=sourceInfiniteWord n b t :=
    (sourceInfiniteHistory_project_word hP n b t').trans (sourceInfiniteRestrict_word P n b t (H _ rfl))
  have HU : smoothHistoryWord hP k (sourceInfiniteAtCutoff hP b) U=sourceInfiniteWord k b u :=
    (sourceInfiniteHistory_project_word hP k b u').trans (sourceInfiniteRestrict_word P k b u (H _ hProd.symm))
  rw [←HT,←HU]
  apply source_actual_smooth_word_decode hP h2 n k _ T U
  · simpa only [HT,HU] using hProd
  · simpa only [HT,HU] using hOff

#print axioms source_infinite_word_decode
#print axioms source_infinite_fixed_product_target_mass
#print axioms source_infinite_fixed_word_mass
end
end QuantitativePratt
