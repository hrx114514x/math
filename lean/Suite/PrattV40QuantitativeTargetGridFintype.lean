import Suite.PrattV40QuantitativeTargetDigits

namespace QuantitativePratt

instance sourceTargetDigitGridFintype (T : Finset ℕ) : Fintype (TargetDigitGrid T) :=
  inferInstanceAs (Fintype (∀ p : T, Fin p.val))

end QuantitativePratt
