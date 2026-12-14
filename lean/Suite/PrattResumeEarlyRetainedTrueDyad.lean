import Suite.PrattResumeEarlyRetainedCoefficients
import Suite.PrattResumeEarlyRetainedEventual

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def prattEarlyRetainedFamily (Good : ℕ→Prop) (M a b j : ℕ) (w : ℝ) (x : ℕ) :
    Finset (List ℕ) :=
  (prattEarlyRunWordsIn (prattEarlyRunSupport w) (fun _ _=>True) j (a*(M+1+x)+b)).filter
    (fun u=>PrattEarlyRetainedWord Good (a*(M+1+x)+b)
      (readPrimePath (a*(M+1+x)+b) u) u)

theorem pratt_early_retained_affine_true_dyad (Good : ℕ→Prop)
    (hGate : PrattEarlyIntermediateGate Good) :
    ∀ᶠ M : ℕ in atTop, ∀ a b j : ℕ, 0<a → 0<j →
      let w := Real.log (M:ℝ)
      (j:ℝ)≤w^(1/32:ℝ) → (a:ℝ)≤Real.exp (w^2) →
      ((b+1:ℕ):ℝ)≤Real.exp (w^2) →
      ∀ I : Finset ℕ, I⊆Finset.range M →
      (∀ x∈I, (a*(M+1+x)+b).Prime ∧ w≤Real.log (a*(M+1+x)+b:ℕ) ∧
        Real.log (a*(M+1+x)+b:ℕ)≤3*w^(4/3:ℝ)) →
      (∑ x∈I,∑ u∈prattEarlyRetainedFamily Good M a b j w x,
          ((a*(M+1+x)+b:ℕ):ℝ)/(readPrimePath (a*(M+1+x)+b) u:ℝ))≤
        ((I.card:ℝ)+2*(M:ℝ)*w^(-(1:ℝ)))*(w^(-(1/128000:ℝ)))^j := by
  filter_upwards [pratt_early_retained_eventual_parameters] with M hPar
  intro a b j ha hj
  dsimp only
  intro hjw haU hbU I hI hRoot
  let w := Real.log (M:ℝ)
  let W := prattEarlyRetainedFamily Good M a b j w
  obtain ⟨hM,hw,hExp,hR,hDJ⟩ := hPar
  obtain ⟨hDim,hD⟩ := hDJ j hjw
  have hGeom (x : ℕ) (hx : x∈I) (u : List ℕ) (hu : u∈W x) :=
    (show u∈prattEarlyRunWordsIn (prattEarlyRunSupport w) (fun _ _=>True) j (a*(M+1+x)+b) ∧
      PrattEarlyRetainedWord Good (a*(M+1+x)+b) (readPrimePath (a*(M+1+x)+b) u) u by
      simpa only [W,prattEarlyRetainedFamily,Finset.mem_filter] using hu)
  refine (Finset.sum_le_sum (fun x hx=>Finset.sum_le_sum (fun u hu=>
    pratt_early_retained_terminal_ratio_le_word Good (hGeom x hx u hu).2 (hRoot x hx).1.pos))).trans ?_
  refine pratt_early_retained_affine_split M a b j w Good hGate hw hExp hR hj hM hDim hD ha I hI W ?_
  intro x hx u hu
  let q := a*(M+1+x)+b
  obtain ⟨hLen,hT⟩ := (pratt_early_run_words_in_mem _ _ _ _ _).mp (hGeom x hx u hu).1
  have hLenR : (u.length:ℝ)≤w^(1/32:ℝ) := by simpa only [hLen] using hjw
  obtain ⟨hWindow,hPrimes⟩ := pratt_early_retained_word_geometry Good (hGeom x hx u hu).2
    (hRoot x hx).1 w hw (hRoot x hx).2.1 (hRoot x hx).2.2 hLenR
  have hA := pratt_early_retained_word_admissible_of_window Good (hGeom x hx u hu).2 w hw
    (fun i hi=>hWindow i hi.le)
  have hMem (q : ℕ) (u : List ℕ)
      (h : PrattEarlyRunAdmissible (prattEarlyRunSupport w) (prattEarlyRunStepIn w Good) q u) :
      ∀ m∈u,m∈prattEarlyRunSupport w := by
    induction u generalizing q with
    | nil => simp
    | cons m u ih =>
      intro k hk
      rcases List.mem_cons.mp hk with he|hm
      · exact he ▸ h.1
      · exact ih (m*q+1) h.2.2 k hm
  exact ⟨(pratt_early_run_words_in_mem _ _ _ _ _).mpr ⟨hLen,hA⟩,
    pratt_early_retained_affine_coefficients w hw a haU u (hMem q u hA) hLenR,
    pratt_early_retained_affine_coefficients w hw (b+1) hbU u (hMem q u hA) hLenR,
    fun i=>hPrimes i.val (Nat.lt_succ_iff.mp i.isLt)⟩

#print axioms pratt_early_retained_affine_true_dyad
end
end Pratt
