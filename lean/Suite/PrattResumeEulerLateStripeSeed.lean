import Suite.PrattResumeEulerLateFullWindow
import Suite.PrattResumeIteratesOrderedProgressionStripe
import Suite.PrattResumeIteratesExactWordPropagation

namespace Pratt
open Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- The literal floor(T)-depth seed witnesses from the manuscript:
one word for each residue of the common increasing parent enumeration.
Only this exact stripe-success event remains an analytical hypothesis. -/
def PrattEulerLateStripeSeed (n X : ℕ) (T ε : ℝ) : Prop :=
  ∀ q : ℕ, q.Prime → (q:ℝ)≤Real.exp ((1-ε/4)*T) →
    let S := prattLiteralProgressionPrimeSet X q
    let J := ⌊Real.exp ((1-ε/4)*T)/(q:ℝ)⌋₊
    ∀ r<J, ∃ i : Fin S.card, i.val%J=r ∧ ∃ w : List ℕ,
      w.length=⌊T⌋₊-1 ∧ cutoffPrimeWord 2 (S.orderEmbOfFin rfl i) w ∧
      readPrimePath (S.orderEmbOfFin rfl i) w∣n

theorem pratt_euler_late_parent_seed_of_stripes (n X : ℕ) (T ε : ℝ) (hn : 0<n)
    (hS : PrattEulerLateStripeSeed n X T ε) : PrattEulerLateParentSeed n T ε := by
  classical
  intro q hq hCut
  let S := prattLiteralProgressionPrimeSet X q
  let J := ⌊Real.exp ((1-ε/4)*T)/(q:ℝ)⌋₊
  let P := prattEulerPeakParents n (⌊T⌋₊-1) q
  have H (r : Fin J) : ∃ i : Fin S.card, i.val%J=r.val ∧ ∃ w : List ℕ,
      w.length=⌊T⌋₊-1 ∧ cutoffPrimeWord 2 (S.orderEmbOfFin rfl i) w ∧
      readPrimePath (S.orderEmbOfFin rfl i) w∣n := hS q hq hCut r.val r.isLt
  let g (r : Fin J) := S.orderEmbOfFin rfl (H r).choose
  have hg : Function.Injective g := by
    intro a b he
    have hi := (S.orderEmbOfFin rfl).injective he
    apply Fin.ext
    rw [←(H a).choose_spec.1,←(H b).choose_spec.1,hi]
  let R := (Finset.univ : Finset (Fin J)).image g
  have hR : R⊆P := by
    intro p hp
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w,hLen,hW,hTop⟩ := (H r).choose_spec.2
    have hgS : g r∈S := S.orderEmbOfFin_mem rfl _
    have hgP : (g r).Prime := (Finset.mem_filter.mp hgS).2.1
    have hgR : (g r)%q=1 := (Finset.mem_filter.mp hgS).2.2
    have hgD : g r∣phiAt n (⌊T⌋₊-1) := by
      simpa only [hLen] using pratt_word_dvd_euler_exact 2 n (g r) w hW hTop
    have hDP : q∣g r-1 := by
      refine ⟨g r/q,?_⟩
      have Hmod := Nat.mod_add_div (g r) q
      rw [hgR] at Hmod
      omega
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hgP,hgD,(phiAt_pos hn _).ne'⟩,hDP⟩
  have Hcard := Finset.card_le_card hR
  unfold R at Hcard
  rw [Finset.card_image_of_injective _ hg,Finset.card_univ,Fintype.card_fin] at Hcard
  exact Hcard

theorem pratt_euler_late_full_from_literal_stripes (ε : ℝ) (hε : 0<ε) :
    ∃ T₀ : ℝ,∀ T≥T₀,∀ n X : ℕ, 0<n →PrattEulerLateStripeSeed n X T ε →
      ∀ k : ℕ, T<(k:ℝ) →
      (ε≤prattLateEulerProfile T k →
        prattLcmUpTo ⌊Real.exp ((prattLateEulerProfile T k-ε/2)*T)⌋₊ ∣ phiAt n k) ∧
      T*(prattLateEulerProfile T k-ε)≤Real.log (prattLcmReach (phiAt n k):ℝ) := by
  obtain ⟨Q,H⟩ := pratt_euler_late_full_rounded_eventual ε hε
  exact ⟨Q,fun T hT n X hn hS=>H T hT n hn (pratt_euler_late_parent_seed_of_stripes n X T ε hn hS)⟩

#print axioms pratt_euler_late_full_from_literal_stripes
end
end Pratt
