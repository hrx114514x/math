import Suite.PPTActivationFiniteGame
import Suite.PPTV24QuantDefectWitness
import Suite.PPTV22TraceDominates
import Suite.PPTV15ChoiPSD

namespace PPTActivationFiniteGame
open LeanSuite.PPTSlot
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators Kronecker
noncomputable section

theorem zero_psd_product_trace_mul_zero {D : Type} [Fintype D] [DecidableEq D]
    (R W : Matrix D D ℂ) (r : R.PosSemidef) (w : W.PosSemidef)
    (tr : (W*R).trace=0) : R*W=0 := by
  let S := r.sqrt
  let T := w.sqrt
  let Q := S*T
  have sH : Sᴴ=S := r.posSemidef_sqrt.isHermitian
  have tH : Tᴴ=T := w.posSemidef_sqrt.isHermitian
  have s2 : S*S=R := r.sqrt_mul_self
  have t2 : T*T=W := w.sqrt_mul_self
  have P : (Qᴴ*Q).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Q
  have trQ : (Qᴴ*Q).trace=0 := by
    calc
      _=(T*R*T).trace := by
        dsimp [Q]
        rw [Matrix.conjTranspose_mul,sH,tH,←s2]
        simp only [mul_assoc]
      _=(W*R).trace := by
        rw [Matrix.trace_mul_comm (T*R) T,←mul_assoc,t2]
      _=0 := tr
  have Q0 : Q=0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by
    by_contra! nz
    have h := psd_trace_pos_of_nonzero (Qᴴ*Q) P nz
    rw [trQ,Complex.zero_re] at h
    exact (lt_irrefl (0:ℝ)) h)
  calc
    R*W=(S*S)*(T*T) := by rw [s2,t2]
    _=S*Q*T := by dsimp [Q]; simp only [mul_assoc]
    _=0 := by rw [Q0,mul_zero,zero_mul]

theorem povm_nonzero_some_mulVec {D I : Type} [Fintype D] [Fintype I] [DecidableEq D]
    (E : I→Matrix D D ℂ) (hE : POVM E) (z : D→ℂ) (nz : z≠0) :
    ∃ i,E i*ᵥz≠0 := by
  by_contra! neg
  apply nz
  ext a
  calc
    z a=((1:Matrix D D ℂ)*ᵥz) a := by simp
    _=((∑ i,E i)*ᵥz) a := by rw [hE.2]
    _=∑ i,(E i*ᵥz) a := by
      simp only [Matrix.mulVec,dotProduct,Matrix.sum_apply,Finset.sum_mul]
      rw [Finset.sum_comm]
    _=0 := by simp only [neg,Pi.zero_apply,Finset.sum_const_zero]

theorem column_slotEvaluation {D : Type} [Fintype D] (E : Matrix D D ℂ)
    (h : E.IsHermitian) (a : D) (z : D→ℂ) :
    slotEvaluation (fun b : D=>E b a) z=(E*ᵥz) a := by
  unfold slotEvaluation Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg (fun x=>x*z b) (congrFun (congrFun h a) b)

variable {A B X Y I J : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B]

/-- Zero Born weight makes all column products actual product
zeros of R. This does not assume faithfulness of either effect. -/
theorem losing_weight_zero_exact_product_columns
    (R : Matrix (A×B) (A×B) ℂ) (hR : R.PosSemidef)
    (U : Matrix A A ℂ) (V : Matrix B B ℂ) (hU : U.PosSemidef) (hV : V.PosSemidef)
    (hW : weight R U V=0) (a : A) (b : B) :
    R*ᵥprodVec (fun i : A=>U i a) (fun j : B=>V j b)=0 := by
  have hK := kronecker_psd_explicit U V hU hV
  have z : R*(U⊗ₖV)=0 := zero_psd_product_trace_mul_zero R _ hR hK hW
  ext i
  have E := congrFun (congrFun z i) (a,b)
  exact E

/-- Source converse, stated with the explicit finite candidate
family of all product columns of losing effects. For every nonzero
product vector one of those genuine kernel vectors has nonzero
overlap, so the finite family is unextendible. -/
theorem perfect_play_product_zero_columns_unextendible
    (R : Matrix (A×B) (A×B) ℂ) (hR : R.PosSemidef)
    (U : X→I→Matrix A A ℂ) (V : Y→J→Matrix B B ℂ)
    (hU : ∀ x,POVM (U x)) (hV : ∀ y,POVM (V y))
    (losing : X→Y→I→J→Prop)
    (classical_gap : ∀ f : X→I,∀ g : Y→J,∃ x y,losing x y (f x) (g y))
    (perfect : ∀ x y a b,losing x y a b→weight R (U x a) (V y b)=0) :
    ∀ z : A→ℂ, z≠0→∀ y : B→ℂ,y≠0→
      ∃ (x : X) (w : Y) (a : I) (b : J) (i : A) (j : B),losing x w a b ∧
        R*ᵥprodVec (fun k : A=>U x a k i) (fun k : B=>V w b k j)=0 ∧
        slotEvaluation (prodVec (fun k : A=>U x a k i) (fun k : B=>V w b k j)) (prodVec z y)≠0 := by
  classical
  intro z nz y ny
  choose F hF using (fun x=>povm_nonzero_some_mulVec (U x) (hU x) z nz)
  choose G hG using (fun w=>povm_nonzero_some_mulVec (V w) (hV w) y ny)
  obtain ⟨x,w,hw⟩:=classical_gap F G
  have ai : ∃ i,(U x (F x)*ᵥz) i≠0 := by
    by_contra! h
    exact hF x (funext h)
  have bj : ∃ j,(V w (G w)*ᵥy) j≠0 := by
    by_contra! h
    exact hG w (funext h)
  obtain ⟨i,hi⟩:=ai
  obtain ⟨j,hj⟩:=bj
  letI : Nonempty B := ⟨j⟩
  have zu := (hU x).1 (F x)
  have zv := (hV w).1 (G w)
  refine ⟨x,w,F x,G w,i,j,hw,losing_weight_zero_exact_product_columns _ hR _ _
    zu zv (perfect _ _ _ _ hw) _ _,?_⟩
  rw [quant_product_eval,column_slotEvaluation _ zu.isHermitian,column_slotEvaluation _ zv.isHermitian]
  exact mul_ne_zero hi hj

#print axioms perfect_play_product_zero_columns_unextendible
end
end PPTActivationFiniteGame
