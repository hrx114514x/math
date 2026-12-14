import Suite.PrattResumeActualStateIndex
import Suite.PrattResumeActualSpecialTV

namespace Pratt
open scoped BigOperators
noncomputable section

def prattPathWordSet (M : Finset ℕ) (G : ℕ→Prop) [DecidablePred G] :
    ℕ→ℕ→Finset (List ℕ)
  | 0,_ => {[]}
  | n+1,q =>
    (M.filter (fun m=>G (m*q+1))).biUnion (fun m=>(prattPathWordSet M G n (m*q+1)).image (List.cons m))

theorem prattPathWordSet_weight (M : Finset ℕ) (G : ℕ→Prop) [DecidablePred G]
    (w : ℕ→ℝ) (n q : ℕ) :
    ∑ z∈prattPathWordSet M G n q,(z.map w).prod =
      prattFiniteStateMass M G (fun m p=>m*p+1) w n q := by
  induction n generalizing q with
  | zero => simp [prattPathWordSet,prattFiniteStateMass]
  | succ n ih =>
    rw [prattPathWordSet,prattFiniteStateMass,Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.sum_image (fun a _ b _ he=> (List.cons.inj he).2),←ih,Finset.mul_sum]
      rfl
    · intro a _ b _ h
      apply Finset.disjoint_left.mpr
      intro z h1 h2
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp h1
      obtain ⟨v,hv,H⟩:=Finset.mem_image.mp h2
      exact h (List.cons.inj H).1.symm

def prattSpecialPathWordSet (A M : Finset ℕ) (G : ℕ→Prop) [DecidablePred G]
    (n q : ℕ) : Finset (List ℕ) :=
  (A.filter (fun m=>G (m*q+1))).biUnion (fun m=>(prattPathWordSet M G n (m*q+1)).image (List.cons m))

private theorem indexSum_linear_sum {X : Type*} (S : Finset ℕ) (A : Finset X)
    (w : X→ℝ) (F : X→List ℕ→ℝ) (n : ℕ) :
    prattIndexSum S n (fun l=>∑ a∈A,w a*F a l)=∑ a∈A,w a*prattIndexSum S n (F a) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [prattIndexSum,ih,Finset.mul_sum]
    rw [Finset.sum_comm]

/-- The exact actual specialized TV word sum, with the first multiplier
    set allowed to use a different dyadic band from the tail. -/
theorem pratt_special_path_word_mass_exact (A S : Finset ℕ) (B : ℕ→Finset ℕ)
    (hB : ∀ i,B i⊆prattMultiplierIndex i) (G : ℕ→Prop) [DecidablePred G]
    (w : ℕ→ℝ) (n q : ℕ) :
    ∑ z∈prattSpecialPathWordSet A (S.biUnion B) G n q,(z.map w).prod =
      prattIndexSum S n (fun l=>prattSpecialFirstMass A B G w l q) := by
  rw [prattSpecialPathWordSet,Finset.sum_biUnion]
  · simp only [prattSpecialFirstMass,indexSum_linear_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.sum_image (fun a _ b _ he=> (List.cons.inj he).2)]
    simp only [List.map_cons,List.prod_cons]
    rw [← Finset.mul_sum,prattPathWordSet_weight,pratt_dyadic_union_path_mass S B hB]
  · intro a _ b _ h
    apply Finset.disjoint_left.mpr
    intro z h1 h2
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp h1
    obtain ⟨v,hv,H⟩:=Finset.mem_image.mp h2
    exact h (List.cons.inj H).1.symm

theorem pratt_actual_special_word_bound (I S : Finset ℕ) (Y N n q : ℕ) (F K τ : ℝ)
    (hF : 0≤F) (hK : 1≤K) (hτ : 0≤τ) (hτ₂ : τ≤2)
    (hY : 3904*Real.log 2≤Real.log (Y:ℝ)) (hYp : 0<Y)
    (hCap : prattScale N≤K*Real.log (Y:ℝ))
    (hI : ∀ i∈I,12 ≤ i ∧ Real.log (Y:ℝ)≤prattScale i ∧ prattScale i≤F*Real.log (Y:ℝ))
    (hS : ∀ i∈S,i ≤ N)
    (hq : q.Coprime (prattCutoffModulus Y)) :
    let A := I.biUnion prattMultiplierIndex
    let B (j : ℕ) := if j ≤ N then prattMultiplierIndex j else ∅
    let G (a : ℕ) := a.Coprime (prattCutoffModulus Y)
    ∑ z∈prattSpecialPathWordSet A (S.biUnion B) G n q,(z.map (fun m : ℕ=>τ/(m:ℝ))).prod ≤
      F*(prattSpecialTVConstant K)^(n+1) := by
  dsimp only
  rw [pratt_special_path_word_mass_exact]
  · exact pratt_special_local_TV I S Y N n q F K τ hF hK hτ hτ₂ hY hYp hCap hI hS hq
  · intro i
    split <;> simp

#print axioms pratt_actual_special_word_bound
end
end Pratt
