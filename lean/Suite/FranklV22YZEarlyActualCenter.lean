import Suite.FranklV22YZEarlyActualJet

namespace FranklV22YZEarlyActualCenter
open Set FranklV22YZIntervals FranklV22YZEarlyActualJet

/-- The mean-value witness keeps its sign, as required by the source interval rule. -/
theorem signed_line (f : ℝ → ℝ) (I D : QInterval) (x y : ℝ)
    (hx : Holds I x) (hy : Holds I y)
    (hd : ∀ a, Holds I a → ∃ d, Holds D d ∧ HasDerivAt f d a) :
    ∃ d, Holds D d ∧ f y - f x = d * (y-x) := by
  have interval_sub (a b : ℝ) (ha : Holds I a) (hb : Holds I b)
      (u : ℝ) (hu : u ∈ Icc a b) : Holds I u :=
    ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩
  have positive_line (a b : ℝ) (ha : Holds I a) (hb : Holds I b) (hab : a < b) :
      ∃ d, Holds D d ∧ f b - f a = d * (b-a) := by
    obtain ⟨c,hc,hs⟩ := exists_deriv_eq_slope f hab
      (fun u hu => (hd u (interval_sub a b ha hb u hu)).choose_spec.2.continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interval_sub a b ha hb u ⟨hu.1.le,hu.2.le⟩)).choose_spec.2.differentiableAt.differentiableWithinAt)
    obtain ⟨d,hD,hF⟩ := hd c (interval_sub a b ha hb c ⟨hc.1.le,hc.2.le⟩)
    rw [hF.deriv] at hs
    exact ⟨d,hD,((eq_div_iff (sub_pos.mpr hab).ne').mp hs).symm⟩
  rcases lt_trichotomy x y with h|rfl|h
  · exact positive_line x y hx hy h
  · obtain ⟨d,hD,_⟩ := hd x hx
    exact ⟨d,hD,by ring⟩
  · obtain ⟨d,hD,he⟩ := positive_line y x hy hx h
    exact ⟨d,hD,by linarith only [he]⟩

def centered (V Dq Dm Q M : QInterval) (cq cm : ℚ) : QInterval :=
  add (add V (rmul Dq (sub Q (point cq)))) (rmul Dm (sub M (point cm)))

/-- The two axis movements use actual partial derivatives at points of the
same box. The rational centre may be rounded downward as in the source. -/
theorem actual_two_axis_centered_range (F : ℝ → ℝ → ℝ)
    {V Dq Dm Q M : QInterval} {cq cm : ℚ} {q m : ℝ}
    (hq : Holds Q q) (hm : Holds M m)
    (cQ : Holds Q (cq:ℝ)) (cM : Holds M (cm:ℝ))
    (vc : Holds V (F (cq:ℝ) (cm:ℝ)))
    (hdq : ∀ x y, Holds Q x → Holds M y →
      ∃ d, Holds Dq d ∧ HasDerivAt (fun p => F p y) d x)
    (hdm : ∀ x y, Holds Q x → Holds M y →
      ∃ d, Holds Dm d ∧ HasDerivAt (F x) d y) :
    Holds (centered V Dq Dm Q M cq cm) (F q m) := by
  obtain ⟨dq,hDq,hEq⟩ := signed_line (fun x => F x (cm:ℝ)) Q Dq (cq:ℝ) q cQ hq
    (fun x hx => hdq x (cm:ℝ) hx cM)
  obtain ⟨dm,hDm,hEm⟩ := signed_line (F q) M Dm (cm:ℝ) m cM hm
    (fun y hy => hdm q y hq hy)
  have bq := rmul_ok hDq (sub_ok hq (point_ok cq))
  have bm := rmul_ok hDm (sub_ok hm (point_ok cm))
  convert add_ok (add_ok vc bq) bm using 1
  linarith only [hEq,hEm]

end FranklV22YZEarlyActualCenter
#print axioms FranklV22YZEarlyActualCenter.actual_two_axis_centered_range
