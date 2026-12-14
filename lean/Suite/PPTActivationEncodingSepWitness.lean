import Suite.PPTActivationEncodingCompression
import Suite.PPTActivationWitness
import Suite.PPTProductKernel
namespace PPTActivationEncoding
open LeanSuite.PPTSlot
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 4000000
variable {K Q A B L M : Type}
  [Fintype K] [Nonempty K] [Fintype Q] [Nonempty Q] [DecidableEq Q]
  [Fintype A] [Fintype B] [Fintype L] [Fintype M] [DecidableEq A] [DecidableEq B]

def labelProductSum (x : Q×L→ℂ) (y : Q×M→ℂ) (q : Q) : ℂ :=
  (∑ a,x (q,a))*(∑ b,y (q,b))

theorem raw_product_projector_compression (x : Q×L→ℂ) (y : Q×M→ℂ) (q r : Q) :
    (∑ a : L,∑ b : M,∑ c : L,∑ d : M,
      (x (q,a)*y (q,b))*star (x (r,c)*y (r,d))) =
       labelProductSum x y q * star (labelProductSum x y r) := by
  simp only [labelProductSum,star_mul',star_sum,mul_assoc]
  simp_rw [←Finset.mul_sum,←Finset.sum_mul]
  <;> simp only [mul_assoc]

theorem compressed_separable_gram
    (Z : Matrix ((Q×L)×(Q×M)) ((Q×L)×(Q×M)) ℂ)
    (n : ℕ) (x : Fin n→Q×L→ℂ) (y : Fin n→Q×M→ℂ)
    (repr : ∀ i j,Z i j=∑ k,(x k i.1*y k i.2)*star (x k j.1*y k j.2))
    (q r : Q) :
    encodingLabelCompression Z q r =
      ∑ k,labelProductSum (x k) (y k) q*star (labelProductSum (x k) (y k) r) := by
  simp only [encodingLabelCompression,Matrix.of_apply,repr]
  conv_lhs =>
    enter [2,a,2,b,2,c]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,a,2,b]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  simp only [raw_product_projector_compression]

theorem nonseparable_of_encoding_compressed_support
    (u : Q→K→ℝ) (hu : ∀ q,∑ k,u q k^2=1)
    (Z : Matrix ((Q×L)×(Q×M)) ((Q×L)×(Q×M)) ℂ)
    (gram : ∀ q r,encodingLabelCompression Z q r=(encodingRealGram u q r:ℂ)^2)
    (exclude : ∀ S : Finset Q, (Fintype.card Q:ℝ)/(Fintype.card K:ℝ)≤S.card →
      ∀ a : (↑S : Type)→L, ∀ b : (↑S : Type)→M,
      ∃ q r : (↑S : Type), Z (((q:Q),a q),((r:Q),b r)) (((q:Q),a q),((r:Q),b r))=0) :
    ¬PPTProductKernel.Sep Z := by
  classical
  rintro ⟨n,x,y,re⟩
  have repr (i j : (Q×L)×(Q×M)) :
      Z i j=∑ k,(x k i.1*y k i.2)*star (x k j.1*y k j.2) := by
    rw [re]
    simp only [Matrix.sum_apply]
    rfl
  let z (k : Fin n) := labelProductSum (x k) (y k)
  let S (k : Fin n) := Finset.univ.filter (fun q=>z k q≠0)
  let s : ℝ := (Fintype.card Q:ℝ)/Fintype.card K
  have few (k : Fin n) : ((S k).card:ℝ)<s := by
    by_contra! bad
    have a0 (q : (↑(S k) : Type)) : ∃ a,x k (q.val,a)≠0 := by
      have nz : z k q.val≠0 := (Finset.mem_filter.mp q.property).2
      by_contra! h
      apply nz
      simp [z,labelProductSum,h]
    have b0 (q : (↑(S k) : Type)) : ∃ b,y k (q.val,b)≠0 := by
      have nz : z k q.val≠0 := (Finset.mem_filter.mp q.property).2
      by_contra! h
      apply nz
      simp [z,labelProductSum,h]
    choose af ha using a0
    choose bf hb using b0
    obtain ⟨q,r,zero⟩ := exclude (S k) bad af bf
    let i := (((q:Q),af q),((r:Q),bf r))
    have e : (Z i i).re=∑ j,Complex.normSq (x j i.1*y j i.2) := by
      rw [repr,Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
    have pos : 0<Complex.normSq (x k i.1*y k i.2) :=
      Complex.normSq_pos.mpr (mul_ne_zero (ha q) (hb r))
    have rest : Complex.normSq (x k i.1*y k i.2)≤∑ j,Complex.normSq (x j i.1*y j i.2) :=
      Finset.single_le_sum (f:=fun j=>Complex.normSq (x j i.1*y j i.2))
        (fun j _=>Complex.normSq_nonneg _) (Finset.mem_univ k)
    have zz : Z i i=0 := zero
    rw [zz,Complex.zero_re] at e
    linarith
  have zsum (k : Fin n) : ‖∑ q,z k q‖^2≤((S k).card:ℝ)*∑ q,‖z k q‖^2 :=
    PPTActivationWitness.support_bound _ _ (fun q h=>by simpa [S] using h)
  let v : Fin n→ℝ := fun k=>∑ q,‖z k q‖^2
  let w : Fin n→ℝ := fun k=>‖∑ q,z k q‖^2
  have vc (k : Fin n) : 0≤v k := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have sumV : ∑ k,v k=Fintype.card Q := by
    have t (q : Q) : (∑ k,‖z k q‖^2) = 1 := by
      have eq := (compressed_separable_gram Z n x y repr q q).symm.trans (gram q q)
      have d : encodingRealGram u q q=1 := by simpa [encodingRealGram,pow_two] using hu q
      rw [d,Complex.ofReal_one,one_pow] at eq
      have ee := congrArg Complex.re eq
      have xx (c : ℂ) : (c*star c).re=‖c‖^2 := by
        rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
      simpa only [Complex.re_sum,Complex.one_re,xx,z] using ee
    simp only [v]
    rw [Finset.sum_comm]
    simp only [t,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have sumW : (∑ k,w k) = ∑ q,∑ r,(encodingRealGram u q r)^2 := by
    have e : (∑ q,∑ r,(encodingRealGram u q r:ℂ)^2) =
        ∑ k,(∑ q,z k q)*star (∑ q,z k q) := by
      simp_rw [←gram,compressed_separable_gram Z n x y repr]
      simp_rw [z,star_sum,Finset.sum_mul,Finset.mul_sum]
      conv_lhs =>
        enter [2,q]
        rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
    have ee := congrArg Complex.re e
    have xx (c : ℂ) : (c*star c).re=‖c‖^2 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
    simpa only [w,Complex.re_sum,xx,←Complex.ofReal_pow,Complex.ofReal_re] using ee.symm
  have Qp : (0:ℝ)<Fintype.card Q := by exact_mod_cast Fintype.card_pos (α:=Q)
  have Kp : (0:ℝ)<Fintype.card K := by exact_mod_cast Fintype.card_pos (α:=K)
  have exp : ∃ k,0<v k := by
    by_cases ex : ∃ k,0<v k
    · exact ex
    · have hn (k : Fin n) : v k≤0 := le_of_not_gt (fun hk=>ex (Exists.intro k hk))
      have t : (∑ k,v k) ≤ 0 := Finset.sum_nonpos (fun i _=>hn i)
      linarith
  have strict : (∑ k,w k)<∑ k,s*v k := by
    obtain ⟨k,kv⟩:=exp
    exact Finset.sum_lt_sum (fun j _=>
      (zsum j).trans (mul_le_mul_of_nonneg_right (few j).le (vc j))) ⟨k,Finset.mem_univ _,
      (zsum k).trans_lt (mul_lt_mul_of_pos_right (few k) kv)⟩
  rw [←Finset.mul_sum,sumV,sumW] at strict
  have frame := PPTActivationWitness.frame_bound u hu
  have notlt : s*Fintype.card Q≤∑ q,∑ r,(encodingRealGram u q r)^2 := by
    dsimp [s]
    rw [div_mul_eq_mul_div,←pow_two,div_le_iff₀ Kp]
    simpa [encodingRealGram,mul_comm] using frame
  exact (not_lt_of_ge notlt) strict

#print axioms nonseparable_of_encoding_compressed_support
end
end PPTActivationEncoding
