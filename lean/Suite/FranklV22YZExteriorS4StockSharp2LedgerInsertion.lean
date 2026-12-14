import Suite.FranklV22YZExteriorS4S5SimultaneousPaid

namespace FranklV22YZExteriorS4S5Transport
/-- In 301903316d2d1cf6, a₃=1/8 and V₃ has exactly one copy of a₃ S.
Keeping the other three literal V₃ terms fixed, substitution of the
simultaneous stock bill adds exactly a₃⋅2 I⋆ to the RHS.  The last
premise is the source's hist/KL ledger; this lemma does not prove it. -/
theorem source_301903_three_return_V_exact_sharp2_substitution
    (Stock Sharp2 Omit Curvature TC Istar Jpre Dbit KLjoint : ℝ)
    (hist r AH t Gamma RHS : ℝ)
    (paid : Sharp2+Omit+Curvature+TC≤Stock+2*Istar)
    (ledger : hist-r*AH+(1-t)*Gamma+
      ((1-2*(1/8)/3)*Jpre+(1/8)*Stock+Dbit/2+KLjoint)≤RHS) :
    hist-r*AH+(1-t)*Gamma+
      ((1-2*(1/8)/3)*Jpre+(1/8)*(Sharp2+Omit+Curvature+TC)+Dbit/2+KLjoint)
      ≤ RHS+(1/8)*(2*Istar) := by
  have Q := mul_le_mul_of_nonneg_left paid (by norm_num : 0≤(1/8:ℝ))
  linarith only [Q,ledger]

end FranklV22YZExteriorS4S5Transport
#print axioms FranklV22YZExteriorS4S5Transport.source_301903_three_return_V_exact_sharp2_substitution
