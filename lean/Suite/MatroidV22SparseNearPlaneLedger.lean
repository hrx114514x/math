import Suite.MatroidV22SparsePlaneMassError
import Suite.MatroidV22SparseEqualityPlaneGeometry
import Suite.MatroidV10PrivatePlaneGroupLoads
import Suite.MatroidV10SparseMergedCap

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C]
  [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- The general near-plane geometry and merged-line quantitative
mass bound needed by §11, deriving degrees from the actual uniform
extreme maximizer and living on the original projected line sets. -/
theorem sparse_literal_near_plane_ledger
    (A : Finset E) (ed : E→Finset V) (col : V→C) (d : ℕ) (hd : 2≤d)
    (hC : Fintype.card C=d+1)
    (hSize : ∀ a∈A,(ed a).card=d+1)
    (hColor : ∀ a∈A,∀ c,∃! v,v∈ed a ∧ col v=c)
    (hMeet : ∀ a∈A,∀ b∈A,∃ v,v∈ed a ∧ v∈ed b)
    (x : E→ℝ) (hx : ∀ a,0≤x a)
    (hCap : ∀ v,rankLoad x (A.filter (fun a => v∈ed a))≤1)
    (Δ : ℝ) (hΔ : 0≤Δ) (hMass : rankLoad x A=(d:ℝ)-Δ)
    (hNear : Δ<1/(2*(d:ℝ)-1)) :
    let L := A.image ed
    let U := A.biUnion ed
    L.card=d*d ∧
      (∀ l∈L,∀ m∈L,l≠m → (l∩m).card=1) ∧
      (∀ c,(U.filter (fun v => col v=c)).card=d) ∧
      (∀ v∈U,∀ w∈U,col v≠col w → ∃! l,l∈L ∧ v∈l ∧ w∈l) ∧
      (∀ v∈U,1-Δ≤rankLoad x (A.filter (fun a => v∈ed a))) ∧
      (∑ l∈L,|rankLoad x (A.filter (fun a => ed a=l))-1/(d:ℝ)|)≤((d:ℝ)+1+d)*Δ := by
  classical
  dsimp only
  let F := {e // e∈A}
  letI : Fintype F := Fintype.ofFinset A (fun _ => Iff.rfl)
  let edge (e : F) := ed e.val
  let w (e : F) := x e.val
  have hFT : (∑ e : F,w e)=(d:ℝ)-Δ := by
    rw [← Finset.attach_eq_univ (s := A)]
    change (∑ e ∈ A.attach,x e.val)=_
    rw [Finset.sum_attach]
    exact hMass
  have hRow (v : V) : rankLoad w (FKS.vertexRow edge v)=rankLoad x (A.filter (fun a => v∈ed a)) := by
    have hh : FKS.vertexRow edge v=(A.filter (fun a => v∈ed a)).subtype (fun e => e∈A) := by
      ext a
      rw [@Finset.mem_subtype E (fun e => e∈A) _ (A.filter (fun a => v∈ed a)) a]
      simp [FKS.vertexRow,edge,a.property]
    rw [hh]
    unfold rankLoad
    change (∑ a∈(A.filter (fun e => v∈ed e)).subtype (fun e => e∈A),x a.val)=_
    rw [Finset.sum_subtype_eq_sum_filter x,Finset.filter_eq_self.mpr (fun e he => (Finset.mem_filter.mp he).1)]
  have hWX : w∈FKS.fracSet edge := by
    refine ⟨fun a => hx a.val,?_⟩
    intro v
    change rankLoad w (FKS.vertexRow edge v)≤1
    rw [hRow]
    exact hCap v
  have hn : (d:ℝ)-1/(2*(d:ℝ)-1)<∑ a : F,w a := by
    rw [hFT]
    linarith only [hNear]
  obtain ⟨z,hz,hTotal,hSupp,hUnif,hLin,hAll,hPts,hPair⟩ :=
    near_extremal_partite_family_is_exact_plane edge col d hd hC
      (fun e => hSize e.val e.property) (fun e => hColor e.val e.property)
      (fun e f => hMeet e.val e.property f.val f.property) w hWX hn
  let L := A.image ed
  let U := A.biUnion ed
  let G := {e : F // 0<z e}
  let Z (e : G) := edge e.val
  have hMap : (Finset.univ : Finset G).image Z=L := by
    ext l
    constructor
    · intro hl
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hl
      exact Finset.mem_image.mpr ⟨e.val.val,e.val.property,rfl⟩
    · intro hl
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨a,ha,hEd⟩ := hAll ⟨e,he⟩
      exact Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,hEd⟩
  have hInj : Function.Injective Z := by
    intro e f h
    apply Subtype.ext
    apply Classical.byContradiction
    intro hne
    have hh := hLin e.val f.val e.property f.property hne
    change edge e.val=edge f.val at h
    rw [← h,Finset.inter_self,hSize e.val.val e.val.property] at hh
    omega
  have hLC : L.card=d*d := by
    rw [← hMap,Finset.card_image_of_injective _ hInj,Finset.card_univ]
    exact hSupp
  have hRep (l : Finset V) (hl : l∈L) : ∃ e : G,Z e=l := by
    rw [← hMap] at hl
    obtain ⟨e,_,hh⟩ := Finset.mem_image.mp hl
    exact ⟨e,hh⟩
  have hUse (v : V) : v∈U ↔ ∃ e : G,v∈Z e := by
    constructor
    · intro hv
      obtain ⟨a,ha,hv⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨e,he⟩ := hRep (ed a) (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
      exact ⟨e,he.symm ▸ hv⟩
    · rintro ⟨e,he⟩
      exact Finset.mem_biUnion.mpr ⟨e.val.val,e.val.property,he⟩
  have hVC (c : C) : (U.filter (fun v => col v=c)).card=d := by
    have hEq : (U.filter (fun v => col v=c))=usedColorPoints Z col c := by
      ext v
      simp only [Finset.mem_filter,usedColorPoints,Finset.mem_univ,true_and,hUse]
    rw [hEq]
    exact hPts c
  have hLMeet (l : Finset V) (hl : l∈L) (m : Finset V) (hm : m∈L) (hne : l≠m) : (l∩m).card=1 := by
    obtain ⟨e,he⟩ := hRep l hl
    obtain ⟨f,hf⟩ := hRep m hm
    rw [← he,← hf]
    exact hLin e.val f.val e.property f.property (fun hh => hne (he.symm.trans ((congrArg edge hh).trans hf)))
  have hZ₁ (v : V) (hv : v∈U) : rankLoad z (FKS.vertexRow edge v)=1 := by
    obtain ⟨f,hf⟩ := (hUse v).mp hv
    have hh := private_near_plane_slots_after_merging edge col d hd hC
      (fun e => hSize e.val e.property) (fun e => hColor e.val e.property)
      (fun e f => hMeet e.val e.property f.val f.property) z hz.1 (by
        rw [hTotal,sub_self]
        have hdp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
        positivity)
    have hLow := hh.1 f.val v hf
    rw [hTotal,sub_self,sub_zero] at hLow
    exact le_antisymm (hz.1.2 v) hLow
  have hDeg (v : V) (hv : v∈U) : (L.filter (fun l => v∈l)).card=d := by
    let H := ((Finset.univ : Finset F).filter (fun a => v∈edge a)).filter (fun a => 0<z a)
    have hSum : rankLoad z (FKS.vertexRow edge v)=∑ a∈H,z a := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha hN
      exact le_antisymm (le_of_not_gt (fun h => hN (Finset.mem_filter.mpr ⟨ha,h⟩))) (hz.1.1 a)
    have hSum' : (∑ a∈H,z a)=(H.card:ℝ)*(1/(d:ℝ)) := by
      rw [Finset.sum_congr rfl (fun a ha => hUnif a (Finset.mem_filter.mp ha).2),
        Finset.sum_const,nsmul_eq_mul]
    have hC' : (H.card:ℝ)*(1/(d:ℝ))=1 := hSum'.symm.trans (hSum.symm.trans (hZ₁ v hv))
    have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
    have hCard : H.card=d := by
      have hC'' : (H.card:ℝ)/(d:ℝ)=1 := by simpa [div_eq_mul_inv] using hC'
      exact_mod_cast (div_eq_iff hd0.ne').mp hC'' |>.trans (one_mul _)
    have hImage : H.image edge=L.filter (fun l => v∈l) := by
      ext l
      constructor
      · intro hl
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a.val,a.property,rfl⟩,
          (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2⟩
      · intro hl
        obtain ⟨a,ha⟩ := hRep l (Finset.mem_filter.mp hl).1
        exact Finset.mem_image.mpr ⟨a.val,Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change v∈Z a; rw [ha]; exact (Finset.mem_filter.mp hl).2⟩,a.property⟩,ha⟩
    have hInj : Set.InjOn edge (↑H : Set F) := fun a ha b hb h =>
      congrArg Subtype.val (show (⟨a,(Finset.mem_filter.mp ha).2⟩:G)=⟨b,(Finset.mem_filter.mp hb).2⟩ from hInj h)
    rw [← hImage,Finset.card_image_of_injOn hInj,hCard]
  have hUCard : U.card=(d+1)*d := by
    have hh := Finset.sum_fiberwise U col (fun _ => (1:ℕ))
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,hVC,Finset.card_univ,hC] at hh
    exact hh.symm
  let W (l : Finset V) := rankLoad x (A.filter (fun a => ed a=l))
  have hMassW : (∑ l∈L,W l)=(d:ℝ)-Δ := by
    have hh := Finset.sum_fiberwise_of_maps_to (s := A) (t := L) (g := ed)
      (fun a ha => Finset.mem_image.mpr ⟨a,ha,rfl⟩) x
    exact hh.trans hMass
  have hRowW (v : V) : (∑ l∈L.filter (fun l => v∈l),W l)=rankLoad x (A.filter (fun a => v∈ed a)) := by
    have hFilter (l : Finset V) (hl : l∈L.filter (fun l => v∈l)) :
        (A.filter (fun a => v∈ed a)).filter (fun a => ed a=l)=A.filter (fun a => ed a=l) := by
      ext a
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ (Finset.mem_filter.mp hl).2⟩,h.2⟩⟩
    have hh := Finset.sum_fiberwise_of_maps_to (s := A.filter (fun a => v∈ed a)) (t := L.filter (fun l => v∈l)) (g := ed)
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a,(Finset.mem_filter.mp ha).1,rfl⟩,
        (Finset.mem_filter.mp ha).2⟩) x
    unfold W rankLoad
    rw [← hh]
    exact Finset.sum_congr rfl (fun l hl => by rw [hFilter l hl])
  have hErr := sparse_plane_merged_mass_error L U id W d (by omega) hUCard
    (fun l hl => by obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl; exact hSize a ha)
    hLMeet
    (fun l hl v hv => by obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl; exact Finset.mem_biUnion.mpr ⟨a,ha,hv⟩)
    hDeg (fun v _ => (hRowW v).trans_le (hCap v)) Δ hΔ hMassW
  have hNearLoad (v : V) (hv : v∈U) : 1-Δ≤rankLoad x (A.filter (fun a => v∈ed a)) := by
    have hCol : (∑ a∈U.filter (fun a => col a=col v),rankLoad x (A.filter (fun b => a∈ed b)))=rankLoad x A := by
      have hCsum := rigidity_row_loads_per_color edge col (fun e => hColor e.val e.property) w (col v)
      rw [hFT] at hCsum
      rw [hMass]
      simp_rw [hRow] at hCsum
      rw [← hCsum]
      apply Finset.sum_subset
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
      · intro a ha hn
        have ha' : a∉U := fun h => hn (Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp ha).2⟩)
        have hE : A.filter (fun b => a∈ed b)=∅ := by
          ext b
          simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false]
          exact fun h => ha' (Finset.mem_biUnion.mpr ⟨b,h.1,h.2⟩)
        simp [hE,rankLoad]
    let X := U.filter (fun a => col a=col v)
    have hvX : v∈X := Finset.mem_filter.mpr ⟨hv,rfl⟩
    have hBound : (∑ a∈X.erase v,rankLoad x (A.filter (fun b => a∈ed b)))≤(d:ℝ)-1 := by
      have hh := Finset.sum_le_sum (s := X.erase v) (fun a _ => hCap a)
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_erase_of_mem hvX] at hh
      have hCX : X.card=d := hVC (col v)
      rw [hCX,Nat.cast_sub (by omega : 1≤d),Nat.cast_one] at hh
      exact hh
    have hh := Finset.sum_erase_add X (fun a => rankLoad x (A.filter (fun b => a∈ed b))) hvX
    change (∑ a∈X,rankLoad x (A.filter (fun b => a∈ed b)))=rankLoad x A at hCol
    linarith only [hh,hBound,hCol,hMass]
  refine ⟨hLC,hLMeet,hVC,?_,hNearLoad,hErr⟩
  · intro v hv w hw hne
    obtain ⟨e,he⟩ := (hUse v).mp hv
    obtain ⟨f,hf⟩ := (hUse w).mp hw
    obtain ⟨g,hg,hUni⟩ := hPair v w ⟨e.val,e.property,he⟩ ⟨f.val,f.property,hf⟩ hne
    let a : G := ⟨g,hg.1⟩
    have ha : Z a∈L := by rw [← hMap]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨Z a,⟨ha,hg.2⟩,?_⟩
    intro m hm
    obtain ⟨f,hf⟩ := hRep m hm.1
    have hMem : v∈edge f.val ∧ w∈edge f.val := by
      change v∈Z f ∧ w∈Z f
      rw [hf]
      exact hm.2
    have he := hUni f.val ⟨f.property,hMem⟩
    exact hf.symm.trans (congrArg edge he)

#print axioms sparse_literal_near_plane_ledger
end
end MatroidBounds
