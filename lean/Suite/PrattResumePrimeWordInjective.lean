import Suite.PrattResumeTinyTrieActual

namespace Pratt
noncomputable section

theorem prattPrimeWordVertices_cons (q m : ℕ) (w : List ℕ) :
    prattPrimeWordVertices q (m::w) = q::prattPrimeWordVertices (m*q+1) w := by
  simp [prattPrimeWordVertices,primePathTrace,readPrimePath]

theorem pratt_prime_word_vertices_injective (q : ℕ) (hq : 0<q) :
    Function.Injective (prattPrimeWordVertices q) := by
  intro u v H
  induction u generalizing q v with
  | nil =>
    cases v with
    | nil => rfl
    | cons m v =>
      rw [prattPrimeWordVertices_cons] at H
      change [q]=q::prattPrimeWordVertices (m*q+1) v at H
      have HH := (List.cons.inj H).2
      have HG := primePathTrace_root (m*q+1) v
      change (prattPrimeWordVertices (m*q+1) v).head? = _ at HG
      rw [←HH] at HG
      contradiction
  | cons m u ih =>
    cases v with
    | nil =>
      rw [prattPrimeWordVertices_cons] at H
      change q::prattPrimeWordVertices (m*q+1) u=[q] at H
      have HH := (List.cons.inj H).2
      have HG := primePathTrace_root (m*q+1) u
      change (prattPrimeWordVertices (m*q+1) u).head? = _ at HG
      rw [HH] at HG
      contradiction
    | cons n v =>
      rw [prattPrimeWordVertices_cons,prattPrimeWordVertices_cons] at H
      have H' := (List.cons.inj H).2
      have Hm := primePathTrace_root (m*q+1) u
      have Hn := primePathTrace_root (n*q+1) v
      change (prattPrimeWordVertices (m*q+1) u).head? = _ at Hm
      change (prattPrimeWordVertices (n*q+1) v).head? = _ at Hn
      rw [H',Hn] at Hm
      have Hn' : n*q=m*q := Nat.add_right_cancel (Option.some.inj Hm)
      have Hnm : n=m := (Nat.mul_right_cancel_iff hq).mp Hn'
      subst n
      exact congrArg (List.cons m) (ih (m*q+1) (by omega) H')

/-- Real prime labels give an injective evaluation on the complete set
    of realized multiplier prefixes in the quadratic window. -/
theorem pratt_actual_prime_words_endpoint_injective (Q q : ℕ) (u v : List ℕ) (hq : 0<q)
    (hU : LabelledRoute (lowWindowPrimeLink Q) q (readPrimePath q u) (primePathTrace q u))
    (hV : LabelledRoute (lowWindowPrimeLink Q) q (readPrimePath q v) (primePathTrace q v))
    (hE : readPrimePath q u=readPrimePath q v) : u=v := by
  have HV : LabelledRoute (lowWindowPrimeLink Q) q (readPrimePath q u) (primePathTrace q v) := hE ▸ hV
  have HT := lowWindow_prime_route_unique hU HV
  apply pratt_prime_word_vertices_injective q hq
  simp only [prattPrimeWordVertices,HT,hE]

#print axioms pratt_actual_prime_words_endpoint_injective
end
end Pratt
