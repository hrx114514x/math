import Suite.FranklV22YZExteriorS4IStarLikelihoodNested

namespace FranklV22YZExteriorS4IStar
open Finset Set FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open scoped BigOperators
open Classical

theorem actual_sharp2_le_mean_mixture {I : Type*} [Fintype I]
    (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (w : I→ℝ) (p : I→AB→ℝ)
    (w0 : ∀ i,0≤w i) (w1 : ∑ i,w i=1)
    (p0 : ∀ i z,0≤p i z) (p1 : ∀ i,∑ z,p i z=1)
    (mean : ∀ z,∑ i,w i*p i z=Q x y z) :
    Jsharp2 x y ≤ ∑ i,w i*(rawPsi (p i)+rawR (p i) (Q x y)+2*KL (p i) (Q x y)) := by
  have LB : BddBelow (rawMixtureValues x y) := by
    use 0
    rintro z ⟨n,v,q,v0,v1,q0,q1,Mean,S,rfl⟩
    apply sum_nonneg
    intro i _
    apply mul_nonneg (v0 i)
    have A := rawPsi_nonneg (q i) (q0 i) (q1 i)
    have B := rawR_nonneg_supported (q i) (Q x y) (q0 i) (q1 i) (Q_nonneg x y hx hy) (Q_total x y) (S i)
    have C := KL_supported_nonneg (q i) (Q x y) (q0 i) (q1 i) (Q_nonneg x y hx hy) (Q_total x y) (S i)
    linarith only [A,B,C]
  apply csInf_le LB
  let e := (Fintype.equivFin I).symm
  let P := fun i : I=>if w i=0 then Q x y else p i
  have M (i : I) (z : AB) : w i*P i z=w i*p i z := by by_cases H : w i=0 <;> simp [P,H]
  have S (i : I) (z : AB) (Z : 0<P i z) : 0<Q x y z := by
    by_cases K : w i=0
    · simpa [P,K] using Z
    · have I0 : 0<w i := lt_of_le_of_ne (w0 i) (Ne.symm K)
      have J : 0<p i z := by simpa [P,K] using Z
      have L := single_le_sum (s:=univ) (f:=fun j=>w j*p j z)
        (fun j _=>mul_nonneg (w0 j) (p0 j z)) (mem_univ i)
      rw [mean] at L
      exact (mul_pos I0 J).trans_le L
  refine ⟨Fintype.card I,w∘e,P∘e,fun i=>w0 (e i),?_,?_,?_,?_,fun i=>S (e i),?_⟩
  · exact (Equiv.sum_comp e w).trans w1
  · intro i z
    change 0≤P (e i) z
    unfold P
    split
    · exact Q_nonneg x y hx hy z
    · exact p0 (e i) z
  · intro i
    change ∑ z,P (e i) z=1
    unfold P
    split
    · exact Q_total x y
    · exact p1 (e i)
  · intro z
    change (∑ i,w (e i)*P (e i) z)=Q x y z
    simp_rw [M]
    exact (Equiv.sum_comp e (fun i=>w i*p i z)).trans (mean z)
  · change _=∑ i,w (e i)*(rawPsi (P (e i))+rawR (P (e i)) (Q x y)+2*KL (P (e i)) (Q x y))
    rw [Equiv.sum_comp e (fun i=>w i*(rawPsi (P i)+rawR (P i) (Q x y)+2*KL (P i) (Q x y)))]
    apply sum_congr rfl
    intro i _
    by_cases W : w i=0 <;> simp [P,W]
end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_sharp2_le_mean_mixture
