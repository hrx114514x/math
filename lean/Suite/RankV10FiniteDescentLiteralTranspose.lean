import Suite.RankV10FiniteProductCompressionDescent
import Suite.RankV10ReverseCrossedGram

open scoped Matrix InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1750000

/-- The finite descent initiated by a genuine product direction gives a
terminal literal compressed matrix and its literal partial transpose.
Both compressed Gram realizations retain the full second support.
No asserted bound on terminal surplus is used. -/
theorem product_range_finite_descent_has_literal_transpose
    {A B E E' I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (e : Basis I ℂ A) (f : Basis J ℂ B)
    (x : I → ℂ) (y : J → ℂ)
    (hn : (fun ij : I × J => x ij.1 * y ij.2) ≠ 0)
    (hr : (fun ij : I × J => x ij.1 * y ij.2) ∈
      LinearMap.range (actualGramMatrix (fun ij : I × J => C (e ij.1) (f ij.2))).mulVecLin)
    (hfull : gramSpan C ⊤ ⊤ = ⊤)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b))) :
    ∃ (k : ℕ) (W : Submodule ℂ A),
      1 ≤ k ∧ ActualCompressionChain C k ⊤ W ∧ W < ⊤ ∧
      zeroFiber C W = ⊥ ∧ surplus C W + k ≤ surplus C ⊤ ∧
      (∀ V, ¬ ActualSurplusDrop C W V) ∧
      ∃ (D : W →ₗ[ℂ] B →ₗ[ℂ] E') (Dp : W → B →ₗ[ℂ] E),
        CrossGram (fun a b => D a b) (fun a b => Dp a b) ∧
        (∀ b, (∀ a, D a b = 0) → b = 0) ∧
        let w := Module.finBasis ℂ W
        partialFirst (actualGramMatrix (fun ij : Fin (Module.finrank ℂ W) × J =>
          C (w ij.1) (f ij.2))) =
          actualGramMatrix (fun ij : Fin (Module.finrank ℂ W) × J => D (w ij.1) (f ij.2)) := by
  obtain ⟨k,W,hk,hchain,hW,hzero,hs,hterm⟩ := product_in_range_initiates_finite_surplus_descent
    C _ g e f x y hn hr hfull htwo
  let T := C.comp W.subtype
  let Tp (a : W) := Cp a
  have hT : CrossGram (fun a b => T a b) (fun a b => Tp a b) :=
    fun a c b d => g a c b d
  have hfullT : ∀ b, (∀ a, T a b = 0) → b = 0 := by
    intro b hb
    have h : b ∈ zeroFiber C W := mem_zeroFiber.mpr fun a ha => hb ⟨a,ha⟩
    rwa [hzero,Submodule.mem_bot] at h
  exact ⟨k,W,hk,hchain,hW,hzero,hs,hterm,reverse_crossed_gram_for_partial_first
    T Tp hT hfullT (Module.finBasis ℂ W) f⟩

#print axioms product_range_finite_descent_has_literal_transpose
end PPTRank
