import Suite.MatroidV10RigidityGoodDimension
import Suite.MatroidV10RigidityLocalCharges
import Suite.MatroidV10RigidityGlobalMultiplicity

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E C D : Type} [Fintype E] [Fintype C] [Fintype D] [DecidableEq E]

/-- A certified group is a concrete representative of its set of large
    labels; its local mass and missing-color witnesses are still retained. -/
def CertifiedGoodLabels (B : C → Type) (part : ∀ c,E → B c)
    (large simple : E → Prop) (one : ∀ c,B c → Prop) (x : E → ℝ) (δ : ℝ) (F : Finset E) : Prop :=
  ∃ G : GoodRankGroup B part large simple one,
    G.labels=F ∧ ((Fintype.card C : ℝ)/2 ≤ rankLoad x F) ∧
    ∀ c, ¬(∀ e∈F, one c (part c e)) →
      1-δ ≤ rankLoad x (F.filter (fun e => ¬one c (part c e)))

theorem rigidity_across_realizations_counts
    (B : C → Type) [∀ c, DecidableEq (B c)] (part : ∀ c,E → B c)
    (large : E → Prop) (P : Finset E) (one : ∀ c,B c → Prop)
    (x : E → ℝ) (hx : ∀ e, 0≤x e) (δ : ℝ) (hδ : 0≤δ) (hδ₁ : δ<1)
    (hOne : ∀ c e, e∈P → one c (part c e))
    (hCap : ∀ c b, one c b → rankLoad x (Finset.univ.filter (fun e => part c e=b))≤1)
    (block : D → Finset E) (color : D → C)
    (hTrace : Function.Injective (traceLinear block))
    (hBlock : ∀ c e, one c (part c e) → ∃ a, color a=c ∧ e∈block a)
    (hFiber : ∀ a e f, e∈block a → f∈block a → part (color a) e=part (color a) f)
    (hUnique : ∀ a b, color a=color b → ∀ e, e∈block a → e∈block b → a=b)
    (ex : E → ℝ) (hEx : ∀ e, ex e = ∑ c : C, if ¬one c (part c e) then (1:ℝ) else 0)
    (hP : ∀ e, e∉P → 1≤ex e) (hP0 : ∀ e∈P, ex e=0)
    (Y : ℝ) (hY : ∑ e : E,ex e*x e≤Y) :
    ∃ (U : Finset E) (j p missing : ℕ),
      (∀ F, CertifiedGoodLabels B part large (fun e => e∈P) one x δ F → F⊆U) ∧
      (j:ℝ)*((Fintype.card C:ℝ)/2) ≤ rankLoad x Finset.univ ∧
      rankLoad x U ≤ (p:ℝ)+missing ∧
      p + Fintype.card {e : E // large e} ≤ Fintype.card D+j ∧
      (missing:ℝ)*(1-δ)≤Y-rankLoad x (Finset.univ\P)+rankLoad x (U\P) := by
  classical
  let good := CertifiedGoodLabels B part large (fun e => e∈P) one x δ
  let F : Type := {s : Finset E // good s}
  let S (s : F) := s.val
  let G (s : F) := s.property.choose
  have hRep (i : F) := i.property.choose_spec
  let U := (Finset.univ : Finset F).biUnion S
  let complete (s : F) (c : C) := ∀ e∈S s, one c (part c e)
  let K : Type := {u : F × C // complete u.1 u.2}
  let M : Type := {u : F × C // ¬complete u.1 u.2}
  have hDis (i j : F) (hij : i≠j) : Disjoint (S i) (S j) := by
    apply Finset.disjoint_left.mpr
    intro e hi hj
    have hh := good_groups_equal_of_intersect B part large (fun e => e∈P) one hOne (G i) (G j) e
      (by rwa [(hRep i).1]) (by rwa [(hRep j).1])
    rw [(hRep i).1,(hRep j).1] at hh
    exact hij (Subtype.ext hh)
  have hSum : rankLoad x U = ∑ i : F,rankLoad x (S i) := by
    unfold U rankLoad
    rw [Finset.sum_biUnion (fun i _ j _ h => hDis i j h)]
  refine ⟨U,Fintype.card F,Fintype.card K,Fintype.card M,?_,?_,?_,?_,?_⟩
  · intro A hA e he
    exact Finset.mem_biUnion.mpr ⟨⟨A,hA⟩,Finset.mem_univ _,he⟩
  · have hMass : (∑ _ : F,(Fintype.card C:ℝ)/2) ≤ ∑ i : F,rankLoad x (S i) :=
      Finset.sum_le_sum (fun i _ => (hRep i).2.1)
    rw [← hSum] at hMass
    have hTot : rankLoad x U≤rankLoad x Finset.univ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun e _ _ => hx e)
    simpa [nsmul_eq_mul] using hMass.trans hTot
  · have hUp : (∑ i : F,rankLoad x (S i)) ≤ ∑ _i : F,(Fintype.card C : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      change rankLoad x i.val ≤ _
      rw [← (hRep i).1]
      exact rigidity_good_group_mass_le_colors B part large (fun e => e∈P) one hOne (G i) x hx hCap
    have hCnt : Fintype.card K+Fintype.card M=Fintype.card F*Fintype.card C := by
      rw [← Fintype.card_prod]
      let A := (Finset.univ : Finset (F × C)).filter (fun u => complete u.1 u.2)
      let W := (Finset.univ : Finset (F × C)).filter (fun u => ¬complete u.1 u.2)
      have hA : Fintype.card K=A.card := by simp [K,A,Fintype.card_subtype]
      have hW : Fintype.card M=W.card := by simp [M,W,Fintype.card_subtype]
      have hh : Disjoint A W := by
        apply Finset.disjoint_left.mpr
        intro e he he'
        exact (Finset.mem_filter.mp he').2 (Finset.mem_filter.mp he).2
      have hu : A∪W=Finset.univ := by
        ext u
        by_cases h : complete u.1 u.2 <;> simp [A,W,h]
      rw [hA,hW,← Finset.card_union_of_disjoint hh,hu,Finset.card_univ]
    have hCnt' : (Fintype.card K:ℝ)+(Fintype.card M:ℝ)=(Fintype.card F:ℝ)*Fintype.card C := by
      exact_mod_cast hCnt
    rw [hSum,hCnt']
    simpa [nsmul_eq_mul] using hUp
  · have hNon (i : F) : (S i).Nonempty := ⟨(G i).pivot,by change (G i).pivot∈i.val; rw [← (hRep i).1]; exact (G i).hp⟩
    have hL (i : F) (e : E) (he : e∈S i) : large e :=
      (G i).hLarge e (by rwa [(hRep i).1])
    have hFull (i : F) (c : C) (hc : complete i c) (e : E) (he : e∈S i) :=
      hBlock c e (hc e he)
    have hCapt (i : F) (c : C) (hc : complete i c) (v : D) (hv : color v=c)
        (e : E) (he : e∈S i) (hev : e∈block v) (f : E) (hf : large f) (hfv : f∈block v) :
        f∈S i := by
      have hp := hFiber v f e hfv hev
      rw [hv] at hp
      change f∈i.val
      rw [← (hRep i).1]
      exact (G i).hCapture e (by rwa [(hRep i).1]) c (hc _ he) f hf hp
    have hh := good_group_color_dimension block color large S hNon hDis hL hUnique complete hFull hCapt hTrace
    change Fintype.card {u : F × C // complete u.1 u.2} + Fintype.card {e : E // large e} ≤ _
    omega
  · exact rigidity_missing_colors_pay_multiplicity x hx P S (fun i _ j _ h => hDis i j h)
      (fun c e => ¬one c (part c e)) ex hEx hP hP0 complete δ hδ hδ₁
      (fun i c hc => (hRep i).2.2 c hc) U rfl Y hY

#print axioms rigidity_across_realizations_counts
end
end MatroidBounds
