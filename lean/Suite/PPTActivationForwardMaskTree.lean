import Suite.PPTActivationForwardContraction
import Suite.PPTActivationAdaptive
namespace PPTActivationForward
open LeanSuite.PPTSlot (tensorProductVec)
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq I]

def MaskTree (I : Type) : ℕ→Type
  | 0 => PUnit
  | n+1 => Finset I × (I→MaskTree I n)

noncomputable def MaskTree.fintype (I : Type) [Fintype I] [DecidableEq I] : ∀ n,Fintype (MaskTree I n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 =>
    letI := MaskTree.fintype I n
    inferInstanceAs (Fintype (Finset I × (I→MaskTree I n)))

instance instFintypeMaskTree (n : ℕ) : Fintype (MaskTree I n) := MaskTree.fintype I n

def maskWeight (S : Finset I) (i : I) : ℝ :=
  if i∈S then (S.card:ℝ)⁻¹ else 0

theorem mask_weight_nonneg (S : Finset I) (i : I) : 0≤maskWeight S i := by
  unfold maskWeight
  split_ifs <;> positivity

theorem mask_weight_sum (S : Finset I) (hs : S.Nonempty) : (∑ i,maskWeight S i)=1 := by
  have n : (S.card:ℝ)≠0 := by exact_mod_cast hs.card_pos.ne'
  simp only [maskWeight,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ n]

theorem mask_weight_pos_iff (S : Finset I) (i : I) : 0<maskWeight S i ↔ i∈S := by
  by_cases h : i∈S
  · have hs : (0:ℝ)<S.card := by exact_mod_cast (Finset.Nonempty.card_pos ⟨i,h⟩)
    simp [maskWeight,h,inv_pos.mpr hs]
  · simp [maskWeight,h]

def MaskTree.probability : {n : ℕ} → MaskTree I n → (Fin n→I)→ℝ
  | 0,_,_ => 1
  | _+1,t,w => maskWeight t.1 (w 0) * (t.2 (w 0)).probability (Fin.tail w)

def MaskTree.valid (Good : Finset I→Prop) : {n : ℕ} → MaskTree I n→Prop
  | 0,_ => True
  | _+1,t => Good t.1 ∧ ∀ i,(t.2 i).valid Good

def MaskTree.render : {n : ℕ} → MaskTree I n → PPTActivationAdaptive.Tree I n
  | 0,_ => .leaf
  | _+1,t => .node (maskWeight t.1) (fun i=>(t.2 i).render)

theorem mask_tree_probability_nonneg {n : ℕ} (t : MaskTree I n) (w : Fin n→I) :
    0≤t.probability w := by
  induction n with
  | zero => simp [MaskTree.probability]
  | succ n ih => exact mul_nonneg (mask_weight_nonneg _ _) (ih _ _)

theorem mask_tree_probability_sum (Good : Finset I→Prop) (hne : ∀ S,Good S→S.Nonempty)
    {n : ℕ} (t : MaskTree I n) (ht : t.valid Good) : (∑ w,t.probability w)=1 := by
  classical
  induction n with
  | zero =>
    letI : Unique (Fin 0→I) := ⟨⟨Fin.elim0⟩,fun w=>funext (fun i=>Fin.elim0 i)⟩
    simp [MaskTree.probability]
  | succ n ih =>
    let e : I×(Fin n→I) ≃ (Fin (n+1)→I) := Fin.consEquiv (fun _ : Fin (n+1)=>I)
    rw [←Equiv.sum_comp e (fun w=>t.probability w),Fintype.sum_prod_type]
    have ex (i : I) (w : Fin n→I) :
        t.probability (e (i,w))=maskWeight t.1 i*(t.2 i).probability w := rfl
    simp only [ex,←Finset.mul_sum]
    simp only [MaskTree.valid] at ht
    simp_rw [ih _ (ht.2 _),mul_one]
    exact mask_weight_sum _ (hne _ ht.1)

theorem active_mask_tree (b : I→B→ℂ) [Nonempty B] (Good : Finset I→Prop)
    (good : ∀ n (y : (Fin (n+1)→B)→ℂ),y≠0→Good (BobActive b y)) :
    ∀ n (y : (Fin n→B)→ℂ), y≠0 →
      ∃ t : MaskTree I n, t.valid Good ∧
        ∀ w : Fin n→I,0<t.probability w →
          star (tensorProductVec (fun r=>b (w r))) ⬝ᵥ y≠0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro y yn
    letI : Unique (Fin 0→B) := ⟨⟨Fin.elim0⟩,fun w=>funext (fun i=>Fin.elim0 i)⟩
    refine ⟨PUnit.unit,trivial,?_⟩
    intro w _
    simp only [dotProduct,Pi.star_apply,tensorProductVec,Finset.prod_of_isEmpty,
      star_one,one_mul]
    rw [Finset.sum_eq_single default]
    · intro v
      apply yn
      funext w
      exact (congrArg y (Subsingleton.elim w default)).trans v
    · intro i _ ne; exact (ne (Subsingleton.elim _ _)).elim
    · simp
  | succ n ih =>
    intro y yn
    let S := BobActive b y
    let z (i : I) := BobContract (b i) y
    let c : (Fin n→B)→ℂ := fun _=>1
    have cn : c≠0 := by
      intro h
      have h' := congrFun h (fun _=>Classical.choice inferInstance)
      simp [c] at h'
    have hs : ∀ i : I,∃ T : MaskTree I n,T.valid Good ∧
        (z i≠0→∀ w,0<T.probability w→star (tensorProductVec (fun r=>b (w r))) ⬝ᵥ z i≠0) := by
      intro i
      by_cases h : z i=0
      · obtain ⟨T,hT,_⟩ := ih c cn
        exact ⟨T,hT,fun ne=>(ne h).elim⟩
      · obtain ⟨T,hT,hO⟩ := ih (z i) h
        exact ⟨T,hT,fun _=>hO⟩
    choose T TT using hs
    let tt : MaskTree I (n+1) := (S,T)
    refine ⟨tt,⟨good n y yn,fun i=>(TT i).1⟩,?_⟩
    intro w h
    have hm : 0<maskWeight S (w 0)*(T (w 0)).probability (Fin.tail w) := h
    have hp := mask_tree_probability_nonneg (T (w 0)) (Fin.tail w)
    have hw : 0<maskWeight S (w 0) := pos_of_mul_pos_left hm hp
    have ht : 0<(T (w 0)).probability (Fin.tail w) := pos_of_mul_pos_right hm hw.le
    have hz : z (w 0)≠0 := (bob_active_iff b y (w 0)).1 ((mask_weight_pos_iff _ _).1 hw)
    rw [bob_tensor_word_contraction]
    exact (TT (w 0)).2 hz (Fin.tail w) ht

#print axioms active_mask_tree
#print axioms mask_tree_probability_sum
end
end PPTActivationForward
