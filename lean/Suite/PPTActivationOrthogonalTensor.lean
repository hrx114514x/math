import Suite.PPTActivationOrthogonalGraph
import Suite.PPTActivationOrthogonalSizeGap
import Suite.PPTActivationEncodingConditional
namespace PPTActivationOrthogonal
open PPTActivationEncoding (encodingRealGram EncodingOrthogonalSubset)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4300000
variable {Q K : Type} [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K]

def graphWordTensor (u : Q→K→ℝ) : (n : ℕ)→GraphWords Q n→GraphWords K n→ℝ
  | 0,_,_=>1
  | n+1,q,k=>u q.1 k.1*graphWordTensor u n q.2 k.2

theorem graph_word_tensor_gram (u : Q→K→ℝ) (n : ℕ) (q r : GraphWords Q (n+1)) :
    encodingRealGram (graphWordTensor u (n+1)) q r=
      encodingRealGram u q.1 r.1*encodingRealGram (graphWordTensor u n) q.2 r.2 := by
  unfold encodingRealGram
  change (∑ k : K×GraphWords K n,
      (u q.1 k.1*graphWordTensor u n q.2 k.2)*(u r.1 k.1*graphWordTensor u n r.2 k.2))=_
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem graph_word_tensor_gram_zero (u : Q→K→ℝ) (n : ℕ) (q r : GraphWords Q n) :
    encodingRealGram (graphWordTensor u n) q r=0 ↔
      graphWordAdjacency (fun q r=>encodingRealGram u q r=0) n q r := by
  induction n with
  | zero => norm_num [graphWordAdjacency,encodingRealGram,graphWordTensor,GraphWords,graphWords_card]
  | succ n ih => rw [graph_word_tensor_gram,mul_eq_zero,ih]; rfl

theorem graph_word_tensor_unit (u : Q→K→ℝ) (hu : ∀ q,∑ k,u q k^2=1) (n : ℕ) (q : GraphWords Q n) :
    ∑ k,graphWordTensor u n q k^2=1 := by
  have e : ∀ q,encodingRealGram u q q=1 := by intro q; simpa [encodingRealGram,pow_two] using hu q
  have h : encodingRealGram (graphWordTensor u n) q q=1 := by
    induction n with
    | zero => norm_num [encodingRealGram,graphWordTensor,GraphWords,graphWords_card]
    | succ n ih =>
      rw [graph_word_tensor_gram,e,ih,one_mul]
  simpa [encodingRealGram,pow_two] using h

theorem from_fw_to_dense_ortho {Q K : Type} [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K]
    (u : Q→K→ℝ) (hu : ∀ q,∑ k,u q k^2=1) (a t : ℕ)
    (base : ∀ S : Finset Q, (∀ x∈S,∀ y∈S,x≠y→encodingRealGram u x y≠0)→S.card≤a)
    (b0 : 0<Fintype.card Q) (d0 : 0<Fintype.card K)
    (gap : t*a*(Fintype.card K)^t < Fintype.card Q)
    (l : ℕ) (lt : l≤2^t)
    (S : Finset (GraphWords Q t))
    (large : (Fintype.card (GraphWords Q t):ℝ)/(Fintype.card (GraphWords K t):ℝ)≤S.card) :
    ∃ W : Finset (GraphWords Q t),W⊆S ∧ EncodingOrthogonalSubset (graphWordTensor u t) l W := by
  classical
  let e (q r : Q) := encodingRealGram u q r=0
  have es : Symmetric e := by
    intro q r h
    change encodingRealGram u q r=0 at h
    change encodingRealGram u r q=0
    rwa [PPTActivationEncoding.encoding_real_gram_symm u r q]
  have full : ∃ W⊆S,W.card=2^t ∧ DenseClique (graphWordAdjacency e t) W := by
    by_contra no
    have bad := graph_words_no_clique_bound e es a base t S no
    rw [graphWords_card,graphWords_card,Nat.cast_pow,Nat.cast_pow] at large
    let b : ℝ := Fintype.card Q
    let d : ℝ := Fintype.card K
    have bp : 0<b := by dsimp [b]; exact_mod_cast b0
    have dp : 0<d := by dsimp [d]; exact_mod_cast d0
    have lb : b^t≤S.card*d^t := (div_le_iff₀ (pow_pos dp _)).mp large
    have ub : (S.card:ℝ)*b≤(t:ℝ)*a*b^t := by dsimp [b]; exact_mod_cast bad
    have g : (t:ℝ)*a*d^t<b := by dsimp [b,d]; exact_mod_cast gap
    have impossible : b^t*b<b^t*b := calc
      _≤((S.card:ℝ)*d^t)*b := mul_le_mul_of_nonneg_right lb bp.le
      _=((S.card:ℝ)*b)*d^t := by ring
      _≤((t:ℝ)*a*b^t)*d^t := mul_le_mul_of_nonneg_right ub (pow_nonneg dp.le _)
      _=b^t*((t:ℝ)*a*d^t) := by ring
      _<_ := mul_lt_mul_of_pos_left g (pow_pos bp _)
    exact (lt_irrefl _) impossible
  obtain ⟨W,ws,wc,ww⟩ := full
  obtain ⟨W',w'w,w'c⟩ := Finset.exists_subset_card_eq (s:=W) (n:=l) (by rw [wc]; exact lt)
  exact ⟨W',w'w.trans ws,w'c,fun q r qr rr nq=>
    (graph_word_tensor_gram_zero u t q r).2 (ww q (w'w qr) r (w'w rr) nq)⟩

/-- The manuscript's real orthogonality family, with actual coordinates,
independent of any later game or protocol. -/
theorem source_exists_dense_real_orthogonal_family (l : ℕ) :
    ∃ (K Q : Type) (_ : Fintype K) (_ : Fintype Q) (_ : DecidableEq K) (_ : DecidableEq Q),
      ∃ u : Q→K→ℝ, Nonempty K ∧ Nonempty Q ∧
        (∀ q,∑ k,u q k^2=1) ∧
        ∀ W : Finset Q,(Fintype.card Q:ℝ)/(Fintype.card K:ℝ)≤W.card →
          ∃ S : Finset Q,S⊆W ∧ EncodingOrthogonalSubset u l S := by
  classical
  let t := l
  obtain ⟨p,prime,ineq⟩ := prime_with_orthogonal_size_gap t
  letI : Fact p.Prime := ⟨prime⟩
  have p0 : 0<p := prime.pos
  let D := Fin (4*p)
  have dim : Fintype.card D=4*p := Fintype.card_fin _
  let anchor : D := ⟨0,by change 0<4*p; omega⟩
  let Q := AnchoredSets D p anchor
  let a := Fintype.card {S : Finset D // S.card≤p-1}
  let b := Fintype.card Q
  let u : Q→D→ℝ := fun S=>signUnit S.val
  have al : (a:ℝ)≤(81/8:ℝ)^p := by
    have eq : a=∑ j∈Finset.range p,(4*p).choose j := by
      dsimp only [a]
      rw [count_squarefree_sets p p0,dim]
    rw [eq,Nat.cast_sum]
    exact squarefree_choose_exp_upper p
  have bl : (16:ℝ)^p≤(4*(p:ℝ)+1)*2*(b:ℝ) := by
    exact_mod_cast anchored_sets_exp_lower dim anchor
  have gb : (t:ℝ)*a*((4*p:ℕ):ℝ)^t*(2*(4*p+1):ℝ)<
      (b:ℝ)*(2*(4*p+1):ℝ) := by
    calc
      _≤(t:ℝ)*(81/8:ℝ)^p*((4*p:ℕ):ℝ)^t*(2*(4*p+1):ℝ) := by
        gcongr
      _<(16:ℝ)^p := by simpa only [mul_assoc,mul_comm,mul_left_comm] using ineq
      _≤_ := by simpa only [mul_assoc,mul_comm,mul_left_comm] using bl
  have gap : t*a*(Fintype.card D)^t<b := by
    rw [dim]
    have gg := lt_of_mul_lt_mul_right gb (by positivity : (0:ℝ)≤2*(4*p+1))
    exact_mod_cast gg
  have b0 : 0<b := by omega
  have d0 : 0<Fintype.card D := by rw [dim]; omega
  have hu (q : Q) : ∑ k,u q k^2=1 := sign_unit_norm _ d0
  have base (S : Finset Q) (h : ∀ x∈S,∀ y∈S,x≠y→encodingRealGram u x y≠0) : S.card≤a := by
    rw [←Fintype.card_coe S]
    refine anchored_family_no_pair_bound dim anchor (fun w : (↑S : Type)=>w.val.val)
      (fun w v eq=>Subtype.ext (Subtype.ext eq))
      (fun w=>w.val.property.1) (fun w=>w.val.property.2) ?_
    intro w v neq
    exact h w.val w.property v.val v.property (fun e=>neq (Subtype.ext e))
  have nonq : Nonempty (GraphWords Q t) :=
    Fintype.card_pos_iff.mp (by rw [graphWords_card]; exact pow_pos b0 _)
  have nonk : Nonempty (GraphWords D t) :=
    Fintype.card_pos_iff.mp (by rw [graphWords_card]; exact pow_pos d0 _)
  refine ⟨GraphWords D t,GraphWords Q t,inferInstance,inferInstance,inferInstance,inferInstance,
    graphWordTensor u t,nonk,nonq,graph_word_tensor_unit u hu t,?_⟩
  exact from_fw_to_dense_ortho u hu a t base b0 d0 gap l (Nat.lt_two_pow_self (n:=l)).le

#print axioms source_exists_dense_real_orthogonal_family
end
end PPTActivationOrthogonal
