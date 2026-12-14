import Suite.FranklV22YZExteriorActualMarkedFactorCharge
import Suite.FranklV22YZExteriorActualThreeFactorBudget
import Suite.FranklV22YZExteriorActualPhysicalMarkedReceipt

namespace FranklV22YZExteriorActualPhysicalOverflowBudget
open Finset Set FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorActualMarkedFactorCharge FranklV22YZExteriorActualMarkedReferenceLaw
open FranklV22YZExteriorActualThreeFactorBudget FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorActualMarkedSingleReturn FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower (event_nonneg event_le_one)
open FranklV22YZExteriorActualCoarseOverflow FranklV22YZExteriorPosting
open FranklV22YZLateS30RawPayments (countReceiptInfo)
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

def markPrefix (p : A→ℝ) (pre : A→P) (om : A→Bool) (eps U : ℝ) (h : P×P) : Prop :=
  (high eps U (forecast p pre om h.1) ∧ low eps (forecast p pre om h.2)) ∨
  (low eps (forecast p pre om h.1) ∧ high eps U (forecast p pre om h.2))

def physicalEvent (p : A→ℝ) (pre : A→P) (om : A→Bool) (eps U : ℝ) (split : Bool)
    (z : A×A) : Prop :=
  if split then markedSplit eps U (fun a=>forecast p pre om (pre a)) om z
  else highSole eps U (fun a=>forecast p pre om (pre a)) om z

omit [Fintype P] in
theorem physicalEvent_marked (p : A→ℝ) (pre : A→P) (om : A→Bool) (eps U : ℝ)
    (split : Bool) (z : A×A) :
    physicalEvent p pre om eps U split z → markPrefix p pre om eps U (pre z.1,pre z.2) := by
  cases split
  · intro E
    rcases E with ⟨⟨H,_⟩,⟨L,_⟩⟩|⟨⟨L,_⟩,⟨H,_⟩⟩
    · exact Or.inl ⟨H,L⟩
    · exact Or.inr ⟨L,H⟩
  · intro E
    exact E.1

/-- On a marked pair of own prefixes, the physical event which appears
in the actual (raw, before convolution) return rectangle coincides with
the marked coarse-reference test at the same prefix. -/
theorem marked_prefix_event_eq (p : A→ℝ) (pre : A→P) (om : A→Bool) (eps U : ℝ)
    (split : Bool) (z : A×A) (c : P×P×Bool)
    (R : pre z.1=c.1) (S : pre z.2=c.2.1) (M : markRead p pre om eps U c) :
    physicalEvent p pre om eps U split z ↔ refEvent p pre om eps U split c (nextPair om z) := by
  classical
  rcases M.2 with ⟨H,L⟩|⟨L,H⟩
  · have NH : ¬high eps U (forecast p pre om c.2.1) := fun h => (not_lt_of_ge L.2) h.1
    have NL : ¬low eps (forecast p pre om c.1) := fun h => (not_lt_of_ge h.2) H.1
    cases split <;>
      simp [physicalEvent,markedSplit,marked,highSole,refEvent,nextPair,R,S,H,L,NH,NL]
  · have NH : ¬high eps U (forecast p pre om c.1) := fun h => (not_lt_of_ge L.2) h.1
    have NL : ¬low eps (forecast p pre om c.2.1) := fun h => (not_lt_of_ge h.2) H.1
    cases split <;>
      simp [physicalEvent,markedSplit,marked,highSole,refEvent,nextPair,R,S,H,L,NH,NL]

abbrev PhysicalReceipt (M N : ℕ) := (Fin M→Fin 3) × (Fin N→Bool)

def physicalFine {M N : ℕ} (H : A→Fin M→Bool) (X : A→Fin N→Bool) (pre : A→P) (z : A×A) :
    PhysicalReceipt M N × (P×P) :=
  (finiteReceipt H X z,(pre z.1,pre z.2))

def physicalDown {M N : ℕ} (i : Fin N) (f : PhysicalReceipt M N × (P×P)) :
    P×P×Bool := (f.2.1,f.2.2,f.1.2 i)

theorem physicalDown_exact {M N : ℕ} (H : A→Fin M→Bool) (X : A→Fin N→Bool) (pre : A→P)
    (i : Fin N) (a : A×A) :
    ownUnionReceipt pre (fun a=> !(X a i)) a = physicalDown i (physicalFine H X pre a) := by
  change (pre a.1,pre a.2,!(!(X a.1 i) && !(X a.2 i)))=(pre a.1,pre a.2,X a.1 i || X a.2 i)
  cases E : X a.1 i <;> cases F : X a.2 i <;> rfl

theorem physical_marked_fine_event_eq {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin N)
    (d : A×A) (eps U : ℝ) (split : Bool)
    (f : PhysicalReceipt M N × (P×P))
    (M0 : 0<commonMass (fun z=>p z.1*p z.2) (physicalFine H X pre) f)
    (M1 : markRead p pre (fun a=> !(X a i)) eps U (physicalDown i f)) :
    let om := fun a=> !(X a i)
    let law := commonLaw (fun z=>p z.1*p z.2) (physicalFine H X pre) d f
    oneReturnEvent law (physicalEvent p pre om eps U split)=
      oneReturnEvent law (fun a=>refEvent p pre om eps U split (physicalDown i f) (nextPair om a)) := by
  classical
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let fine := physicalFine H X pre
  let law := commonLaw w fine d f
  let om := fun a=> !(X a i)
  have W0 (z : A×A) : 0≤w z := mul_nonneg (p0 _) (p0 _)
  have W1 : ∑ z,w z=1 := by
    change (∑ z : A×A,p z.1*p z.2)=1
    rw [Fintype.sum_prod_type]
    simp [←mul_sum,p1]
  have L0 := (common_law_exact_factor w fine d W0 W1).2.2.1 f
  change oneReturnEvent law (physicalEvent p pre om eps U split)=
    oneReturnEvent law (fun a=>refEvent p pre om eps U split (physicalDown i f) (nextPair om a))
  unfold oneReturnEvent
  apply sum_congr rfl
  intro a _
  by_cases R : law a=0
  · split <;> split <;> simp [R]
  · have L := lt_of_le_of_ne (L0 a) (Ne.symm R)
    obtain ⟨J,_⟩ := (positive_common_support w W0 W1 fine d M0 a).mp L
    have R1 : pre a.1=(physicalDown i f).1 := congrArg (fun x=>x.2.1) J
    have R2 : pre a.2=(physicalDown i f).2.1 := congrArg (fun x=>x.2.2) J
    have E := marked_prefix_event_eq p pre om eps U split a (physicalDown i f) R1 R2 M1
    simp [E]

theorem physical_discount_unit {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (d : A×A) (i : Fin N) (eps U : ℝ) (f : PhysicalReceipt M N × (P×P)) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let om := fun a=> !(X a i)
    let q := commonLaw w (finiteReceipt H X) d
    let m := fun r=>∑ j,if markPrefix p pre om eps U j then
                            commonMass (q r) (fun a=>(pre a.1,pre a.2)) j else 0
    (if f.1.2 i ∧ markPrefix p pre om eps U f.2 then (m f.1)^2 else 0)∈Icc (0:ℝ) 1 := by
  classical
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let q := commonLaw w (finiteReceipt H X) d f.1
  let pre2 := fun a : A×A=>(pre a.1,pre a.2)
  let mark := markPrefix p pre (fun a=> !(X a i)) eps U
  have W0 (z : A×A) : 0≤w z := mul_nonneg (p0 _) (p0 _)
  have W1 : ∑ z,w z=1 := by
    change (∑ z : A×A,p z.1*p z.2)=1
    rw [Fintype.sum_prod_type]
    simp [←mul_sum,p1]
  have H := common_law_exact_factor w (finiteReceipt H X) d W0 W1
  have J := common_law_exact_factor q pre2 d (H.2.2.1 f.1) (H.2.2.2.1 f.1)
  let m := ∑ j,if mark j then commonMass q pre2 j else 0
  have M0 : 0≤m := sum_nonneg fun j _=>by
    by_cases T : mark j <;> simp [T,J.1 j]
  have M1 : m≤1 := by
    rw [←J.2.1]
    exact sum_le_sum fun j _=>by by_cases T : mark j <;> simp [T,J.1 j]
  change (if f.1.2 i ∧ mark f.2 then m^2 else 0)∈Icc (0:ℝ) 1
  by_cases T : f.1.2 i ∧ mark f.2
  · rw [if_pos T]
    exact ⟨sq_nonneg _,pow_le_one₀ M0 M1⟩
  · simp [T]

noncomputable def inverseSlope (cap r : ℝ) := r*(1-r)/(2*(cap-r))

theorem inverseSlope_payment {cap r v ν : ℝ} (R0 : (1/2:ℝ)≤r) (R1 : r<cap) (C1 : cap<1)
    (H : (2*(cap-r)/(r*(1-r)))*v≤ν) : v ≤ inverseSlope cap r*ν := by
  have P : 0<r*(1-r) := mul_pos (by linarith only [R0]) (sub_pos.mpr (R1.trans C1))
  have Q : 0<2*(cap-r) := mul_pos (by norm_num) (sub_pos.mpr R1)
  have J : (2*(cap-r))*v≤ν*(r*(1-r)) := by
    exact (div_le_iff₀ P).mp (by simpa [div_mul_eq_mul_div] using H)
  unfold inverseSlope
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ Q).mpr (by simpa [mul_comm,mul_left_comm,mul_assoc] using J)

end FranklV22YZExteriorActualPhysicalOverflowBudget
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.physical_marked_fine_event_eq
