import Suite.PrattV14LinearFormSieve

namespace Pratt

/-- Forbidden local classes for the actual two successor forms
    n*m+1 and h*(n*m+1)+1 with m the variable. If p divides h, only
    the first form forbids a class; otherwise there are two. -/
private theorem linear_root_iff {p : ℕ} [Fact p.Prime] (a b : ZMod p) (ha : a ≠ 0)
    (x : ZMod p) : a*x+b=0 ↔ x=-(b/a) := by
  simpa [linearForbiddenRoot,neg_div] using
    (linear_eq_zero_iff_root (fun _ : Unit => a) (fun _ => b) () ha x)

theorem two_step_forbidden_card {p : ℕ} [Fact p.Prime] (n h : ZMod p)
    (hn : n ≠ 0) :
    (Finset.univ.filter (fun m : ZMod p =>
      n*m+1=0 ∨ h*(n*m+1)+1=0)).card = if h=0 then 1 else 2 := by
  classical
  by_cases hh : h=0
  · simp only [hh,if_true,zero_mul,zero_add,one_ne_zero,or_false]
    have H : Finset.univ.filter (fun m : ZMod p => n*m+1=0) =
        {-(1/n)} := by
      ext m
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      simpa [linearForbiddenRoot,neg_div] using
        (linear_eq_zero_iff_root (fun _ : Unit => n) (fun _ => 1) () hn m)
    rw [H,Finset.card_singleton]
  · simp only [hh,if_false]
    have hhn := mul_ne_zero hh hn
    let a := -(1/n)
    let b := -((h+1)/(h*n))
    have H : ∀ m : ZMod p, h*(n*m+1)+1=0 ↔ m=b := by
      intro m
      change _ ↔ m = -((h+1)/(h*n))
      rw [show h*(n*m+1)+1 = (h*n)*m+(h+1) by ring]
      exact linear_root_iff _ _ hhn _
    have hab : a ≠ b := by
      intro eq
      have HA : n*a+1=0 := (linear_root_iff n 1 hn a).mpr rfl
      have HB := (H a).mpr eq
      rw [HA,mul_zero,zero_add] at HB
      exact one_ne_zero HB
    have HE : Finset.univ.filter (fun m : ZMod p => n*m+1=0 ∨ h*(n*m+1)+1=0) =
        {a,b} := by
      ext m
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
        Finset.mem_singleton,H,linear_root_iff n 1 hn]
      rfl
    simp [HE,hab]

#print axioms two_step_forbidden_card
end Pratt
