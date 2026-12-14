import Suite.PrattV40QuantitativeInfiniteActualGeometricGain
import Suite.PrattV40QuantitativeSourceLiteralFullGap

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators ENNReal
noncomputable section

/-- Literal §§2–4 light block for all primes, not just the projective
finite process. The proof works for arbitrary starting state as a
path-weight bound and hence applies whenever the process is defined. -/
theorem source_literal_all_prime_light_block :
    ∀ᶠ n : ℕ in atTop, ∀ b : SourceInfiniteState,
      (∑' t : SourceInfiniteHistory (sourceLiteralLength n) b,
        if sourceLiteralLightWord n (1/10000) (sourceInfiniteWord (sourceLiteralLength n) b t)
        then sourceInfiniteWordProbability (sourceInfiniteWord (sourceLiteralLength n) b t) else 0)
        ≤ ENNReal.ofReal (1-1/134217728) := by
  filter_upwards [source_literal_cutoff_light_block] with n H b
  apply source_infinite_word_event_of_cutoff (2*n) (sourceLiteralLength n) b
  intro y hy P hP hPy b'
  exact H y P hP (by exact_mod_cast hy) hPy b'

#print axioms source_literal_all_prime_light_block
end
end QuantitativePratt
