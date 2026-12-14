import Suite.PPTActivationOrthogonalFWBound
import Suite.PPTActivationEncodingOuterGram
import Mathlib.Data.Finset.Powerset
namespace PPTActivationOrthogonal
open PPTActivationEncoding (encodingRealGram)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2900000
variable {D : Type} [Fintype D] [DecidableEq D]

def signUnit (S : Finset D) (i : D) : ℝ :=
  (2*(if i∈S then 1 else 0)-1)/Real.sqrt (Fintype.card D)

theorem sign_unit_norm (S : Finset D) (dpos : 0<Fintype.card D) :
    ∑ i,signUnit S i^2=1 := by
  have h (i : D) : signUnit S i^2=(Fintype.card D:ℝ)⁻¹ := by
    unfold signUnit
    rw [div_pow, Real.sq_sqrt (by positivity)]
    by_cases e : i∈S <;> norm_num [e,div_eq_mul_inv]
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast dpos.ne')

theorem sign_gram_intersection {p : ℕ} (dim : Fintype.card D=4*p) (p0 : 0<p)
    (S T : Finset D) (hs : S.card=2*p) (ht : T.card=2*p) :
    encodingRealGram (signUnit (D:=D)) S T=0 ↔ (S∩T).card=p := by
  classical
  let d : ℝ := Fintype.card D
  have d0 : 0<d := by dsimp [d]; rw [dim]; positivity
  let a (i : D) : ℝ := if i∈S then 1 else 0
  let b (i : D) : ℝ := if i∈T then 1 else 0
  have sa : (∑ i,a i)=S.card := by
    simp only [a,Finset.sum_boole,Finset.filter_univ_mem]
  have sb : (∑ i,b i)=T.card := by
    simp only [b,Finset.sum_boole,Finset.filter_univ_mem]
  have ab : (∑ i,a i*b i)=(S∩T).card := by
    have e (i:D) : a i*b i=if i∈S∩T then 1 else 0 := by
      by_cases h : i∈S <;> by_cases h' : i∈T <;> simp [a,b,h,h']
    simp only [e,Finset.sum_boole,Finset.filter_univ_mem]
  have sqrt : Real.sqrt d*Real.sqrt d=d := by rw [←pow_two,Real.sq_sqrt d0.le]
  have calc0 : encodingRealGram (signUnit (D:=D)) S T =
      (4*((S∩T).card:ℝ)-2*(S.card:ℝ)-2*(T.card:ℝ)+d)/d := by
    unfold encodingRealGram signUnit
    calc
      _ = ∑ i,(4*(a i*b i)-2*a i-2*b i+1)/d := by
        apply Finset.sum_congr rfl
        intro i _
        change ((2*a i-1)/Real.sqrt d)*((2*b i-1)/Real.sqrt d)=_
        rw [div_mul_div_comm,sqrt]
        congr 1
        ring
      _ = _ := by
        simp only [div_eq_mul_inv,← Finset.sum_mul,
          Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sa,sb,ab,
          Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,d]
  rw [calc0,div_eq_zero_iff]
  simp only [d0.ne',or_false,hs,ht,Nat.cast_mul,Nat.cast_ofNat]
  have hd : d=4*(p:ℝ) := by dsimp [d]; exact_mod_cast dim
  rw [hd]
  constructor
  · intro z
    have xx : ((S∩T).card:ℝ)=p := by linarith
    exact_mod_cast xx
  · intro eq
    rw [eq]
    ring

theorem anchored_family_no_pair_bound {p : ℕ} [Fact p.Prime] (dim : Fintype.card D=4*p)
    {W : Type} [Fintype W] (anchor : D) (samples : W→Finset D)
    (inj : Function.Injective samples) (hs : ∀ w,(samples w).card=2*p)
    (ha : ∀ w,anchor∈samples w)
    (no : ∀ w v,w≠v→encodingRealGram (signUnit (D:=D)) (samples w) (samples v)≠0) :
    Fintype.card W≤Fintype.card {S : Finset D // S.card≤p-1} := by
  have hp : 0<p := (Fact.out : p.Prime).pos
  apply squarefree_diagonal_bound p samples hs
  intro w v neq
  refine ⟨Finset.card_pos.mpr ⟨anchor,Finset.mem_inter.mpr ⟨ha w,ha v⟩⟩,?_,?_⟩
  · have hh : samples w∩samples v ⊂ samples w := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,?_⟩
      intro eq
      have sub : samples w⊆samples v := by rw [←eq]; exact Finset.inter_subset_right
      have same := Finset.eq_of_subset_of_card_le sub (by rw [hs,hs])
      exact neq (inj same)
    rw [←hs w]
    exact Finset.card_lt_card hh
  · intro pEq
    exact no w v neq ((sign_gram_intersection dim hp _ _ (hs w) (hs v)).2 pEq)

#print axioms sign_gram_intersection
#print axioms anchored_family_no_pair_bound
end
end PPTActivationOrthogonal
