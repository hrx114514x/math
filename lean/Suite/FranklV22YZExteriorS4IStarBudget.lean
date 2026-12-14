import Suite.FranklV22YZExteriorS4IStarPrefix
import Suite.FranklV22YZExteriorLiteralReceiptPriceBudget

namespace FranklV22YZExteriorS4IStar
open Finset FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorLiteralReceiptPriceBudget
open FranklV22YZExteriorS4ConditionalInfo
open FranklV22YZEndpointSharpActual (AB U)
open FranklV22YZLateS30RawPayments (countReceiptInfo finiteKL)
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {Ω A R J : Type*} [Fintype Ω] [Fintype A] [Fintype R] [Fintype J]
  [DecidableEq A] [DecidableEq R] [DecidableEq J] [Nonempty J]

noncomputable def coefficientD (p : Ω→ℝ) (a : Ω→J→A) (b : Ω→J→AB)
    (d : Ω) (j : J) (κ : A→ℝ) :=
  ∑ g,commonMass p a g*(κ (g j)*finiteKL (categoryLaw p a d (fun z=>b z j) g)
    (categoryLaw p (fun z=>a z j) d (fun z=>b z j) (g j)))

theorem actual_coarsely_weighted_d_bound (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (a : Ω→J→A) (b : Ω→J→AB) (d : Ω) (j : J) (κ : A→ℝ) (K : ℝ)
    (Cap : ∀ q,κ q≤K) :
    coefficientD p a b d j κ≤K*(hc p (fun z=>b z j) (fun z=>a z j)-hc p (fun z=>b z j) a) := by
  rw [←actual_nested_conditional_KL_entropy_gap p p0 p1 (fun z=>a z j) a (fun g=>g j)
    (fun _=>rfl) d (fun z=>b z j)]
  unfold coefficientD countReceiptInfo
  rw [mul_sum]
  apply sum_le_sum
  intro g _
  have Z := (common_law_exact_factor p a d p0 p1).1 g
  rcases eq_or_lt_of_le Z with Z0|Z0
  · rw [←Z0,zero_mul,zero_mul,mul_zero]
  · rw [mul_left_comm K]
    apply mul_le_mul_of_nonneg_left _ Z0.le
    exact mul_le_mul_of_nonneg_right (Cap (g j))
      (actual_nested_category_kl_nonnegative p p0 p1 (fun z=>a z j) a (fun g=>g j)
        (fun _=>rfl) d (fun z=>b z j) g Z0)

/-- Global S4 budget 5b643f019c72d672 for a coefficient in the source bill.
This is the exact local physical conditional KL averaged over all returns
and reads. K=2 and K=2(1+c) are the two scalar envelopes of interest. -/
theorem actual_S4_global_Istar_budget (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1) (n : ℕ)
    (a : ℕ→Ω→J→A) (b : ℕ→Ω→J→AB) (r : ℕ→Ω→R) (t : ℕ→Ω→Bool)
    (j0 : J) (d : Ω) (f : ℕ→J→A→R)
    (Decode : ∀ i<n,∀ j,r i=f i j ∘ (fun z=>a i z j))
    (Append : ∀ i<n,∃ f : R×Bool→R,r (i+1)=f ∘ pair (r i) (t i))
    (Recover : ∀ i<n,∃ g : R→R×Bool,pair (r i) (t i)=g ∘ r (i+1))
    (Exchange : ∀ i<n,∀ j,hc p (t i) (fun z=>a i z j)=hc p (t i) (fun z=>a i z j0))
    (Terminal : conditionalTC p (a n) (r n)=0)
    (Advance : ∀ i<n,∀ j,∃ f : A×AB→A,(fun z=>a (i+1) z j)=f ∘ pair (fun z=>a i z j) (fun z=>b i z j))
    (Back : ∀ i<n,∀ j,∃ g : A→A×AB,pair (fun z=>a i z j) (fun z=>b i z j)=g ∘ (fun z=>a (i+1) z j))
    (Union : ∀ i<n,∀ j z,U (b i z j)=t i z)
    (κ : ℕ→A→ℝ) (K : ℝ) (K0 : 0≤K) (Cap : ∀ i<n,∀ q,κ i q≤K) :
    let lam := (hObs p (r n)-hObs p (r 0))-∑ i∈range n,hc p (t i) (fun z=>a i z j0)
    let Γ := conditionalTC p (a 0) (r 0)
    let Jpre := ∑ i∈range n,(conditionalTC p (a (i+1)) (r (i+1))-conditionalTC p (a i) (r (i+1)))
    let ar := (Fintype.card J:ℝ)
    let Istar := (ar-1)*lam-Γ-(1-1/ar)*Jpre
    (∑ i∈range n,∑ j,coefficientD p (a i) (b i) d j (κ i))/ar≤K*Istar := by
  dsimp only
  let L := ∑ i∈range n,hc p (t i) (fun z=>a i z j0)
  let lam := (hObs p (r n)-hObs p (r 0))-L
  let Γ := conditionalTC p (a 0) (r 0)
  let ar : ℝ := Fintype.card J
  have ar0 : 0<ar := by
    change 0<(Fintype.card J:ℝ)
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card J)
  let JP := fun i=>conditionalTC p (a (i+1)) (r (i+1))-conditionalTC p (a i) (r (i+1))
  let Z := fun i=>hc p (t i) (fun z=>a i z j0)-hc p (t i) (a i)
  have pref : (∑ i∈range n,Z i)=(ar-1)*lam-Γ-(∑ i∈range n,JP i) :=
    actual_S1_prefix_z_budget p p0 n a r t j0 f Decode Append Recover Exchange Terminal
  have localBound (i : ℕ) (I : i<n) :
      (∑ j,coefficientD p (a i) (b i) d j (κ i)) ≤ K*(ar*Z i+JP i) := by
    let g := fun j=>hc p (fun z=>b i z j) (fun z=>a i z j)-hc p (fun z=>b i z j) (a i)
    have L (j : J) : g j = Z i+
        (hc p (fun z=>b i z j) (pair (fun z=>a i z j) (t i))-
          hc p (fun z=>b i z j) (pair (a i) (t i))) := by
      unfold g Z
      have T : (U ∘ fun z=>b i z j)=t i := funext (Union i I j)
      have A := conditional_entropy_derived_bit p p0 (fun z=>a i z j) (fun z=>b i z j)
      have B := conditional_entropy_derived_bit p p0 (a i) (fun z=>b i z j)
      rw [T,Exchange i I j] at A
      rw [T] at B
      linarith only [A,B]
    have JId := actual_Jpre_entropy_identity p p0 (a i) (b i) (r i) (t i) (f i)
      (fun j z=>congrFun (Decode i I j) z)
    obtain ⟨F,FF⟩ := Append i I
    obtain ⟨G,GG⟩ := Recover i I
    have RR (y : Ω→J→A) : conditionalTC p y (pair (r i) (t i))=conditionalTC p y (r (i+1)) := by
      unfold conditionalTC
      simp_rw [conditionally_relabelled_entropy p p0 _ _ _ F G FF GG]
    have B : conditionalTC p (fun z j=>(a i z j,b i z j)) (r (i+1)) =
        conditionalTC p (a (i+1)) (r (i+1)) := by
      choose uf ufe using Advance i I
      choose vf vfe using Back i I
      have E (j : J) : hc p (fun z=>(a i z j,b i z j)) (r (i+1)) =
          hc p (fun z=>a (i+1) z j) (r (i+1)) := by
        unfold FranklV22YZReceiptFuture.cond
        have X := det_relabel_equal p p0 (pair (r (i+1)) (fun z=>(a i z j,b i z j)))
          (pair (r (i+1)) (fun z=>a (i+1) z j))
          ⟨fun z=>(z.1,uf j z.2),by funext z; exact congrArg (fun w=>(r (i+1) z,w)) (congrFun (ufe j) z)⟩
          ⟨fun z=>(z.1,vf j z.2),by funext z; exact congrArg (fun w=>(r (i+1) z,w)) (congrFun (vfe j) z)⟩
        rw [X]
      unfold conditionalTC
      simp_rw [E]
      have H : hc p (fun z j=>(a i z j,b i z j)) (r (i+1))=hc p (a (i+1)) (r (i+1)) := by
        unfold FranklV22YZReceiptFuture.cond
        have X := det_relabel_equal p p0 (pair (r (i+1)) (fun z j=>(a i z j,b i z j)))
          (pair (r (i+1)) (a (i+1)))
          ⟨fun z=>(z.1,fun j=>uf j (z.2 j)),by
            funext z
            apply Prod.ext
            · rfl
            · funext j; exact congrFun (ufe j) z⟩
          ⟨fun z=>(z.1,fun j=>vf j (z.2 j)),by
            funext z
            apply Prod.ext
            · rfl
            · funext j; exact congrFun (vfe j) z⟩
        rw [X]
      rw [H]
    -- Convert Jpre at a literally appended receipt.
    have RR' : conditionalTC p (fun z j=>(a i z j,b i z j)) (pair (r i) (t i))=
        conditionalTC p (fun z j=>(a i z j,b i z j)) (r (i+1)) := by
      unfold conditionalTC
      simp_rw [conditionally_relabelled_entropy p p0 _ _ _ F G FF GG]
    rw [RR',B,RR] at JId
    change JP i=_ at JId
    have G : (∑ j,g j)≤ar*Z i+JP i := by
      simp_rw [L,sum_add_distrib,sum_const,nsmul_eq_mul]
      change ar*Z i+_≤_
      linarith only [JId,actual_conditional_TC_nonnegative p p0 p1 (pair (a i) (t i)) d (b i)]
    calc
      _ ≤ ∑ j,K*g j := sum_le_sum (fun j _=>actual_coarsely_weighted_d_bound p p0 p1 (a i) (b i) d j (κ i) K (Cap i I))
      _ = K*(∑ j,g j) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left G K0
  have S := sum_le_sum (s:=range n) (fun i I=>localBound i (mem_range.mp I))
  rw [←mul_sum] at S
  have E : (∑ i∈range n,(ar*Z i+JP i))/ar =
      (ar-1)*lam-Γ-(1-1/ar)*(∑ i∈range n,JP i) := by
    rw [sum_add_distrib,←mul_sum,pref]
    field_simp [ar0.ne']
    ring
  change (∑ i∈range n,∑ j,coefficientD p (a i) (b i) d j (κ i))/ar≤_
  calc
    _ ≤ K*(∑ i∈range n,(ar*Z i+JP i))/ar := div_le_div_of_nonneg_right S ar0.le
    _ = _ := by rw [mul_div_assoc,E]

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_S4_global_Istar_budget
