import Suite.PPTV24GrowingSeedRegularFullPanel
import Suite.PPTV24GrowingSeedOrientedPair
import Suite.PPTV24GrowingSeedSpliceGerm
import Suite.PPTV24GrowingSeedGlueLabels
namespace LeanSuite.PPTSlot
open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ
local notation "I" => unitInterval

def seedSplitPivot (i j : B) (k : Sym2 B) : B :=
  seedGlueTwoLabels (Sym2.mk (i,i)) (Sym2.mk (i,j)) i i (fun u=>seedSymInf u.1) k

def seedSplitGauge (d : B→ℝ) (i j : B) (w : ℂ) (k : Sym2 B) : E :=
  if k=Sym2.mk (i,j) then seedPivotRenormalize i (seedHzeroLabeledLift d i k w)
  else seedHzeroLabeledLift d i k w

theorem seed_source_split_base_analytic_transposition
    (d : B→ℝ) (dp : ∀ k,0<d k) (dh : Function.Injective d) (i j : B) (ij : i≠j) :
    ∃ w : ℝ, (w:ℂ)∉seedHzeroBadSet d i ∧
      let q : P := (seedHzeroMove d i (w:ℂ),0)
      let Y := seedSplitGauge d i j (w:ℂ)
      let σ := Equiv.swap (Sym2.mk (i,i)) (Sym2.mk (i,j))
      ∀ (K : P→Sym2 B→E),seedHFamilyGerm (fun k=>(d k:ℂ)) (seedSplitPivot i j) q Y K →
        ∀ (D : (Sym2 B→E)→ℂ), (∀ z, AnalyticAt ℂ D z) →
        ((D∘K =ᶠ[𝓝 q] 0) ↔ (D∘(fun x k=>K x (σ k)) =ᶠ[𝓝 q] 0)) := by
  let D : B→ℂ := fun k=>d k
  let t₀ : ℝ := -(d i+d j)
  let s := seedCollisionRealRates d i j
  let aTag := Sym2.mk (i,i)
  let bTag := Sym2.mk (i,j)
  have ab : aTag≠bTag := by
    intro e
    have h := Sym2.mk_eq_mk_iff.mp e
    rcases h with h|h
    · exact ij (congrArg Prod.snd h)
    · exact ij (congrArg Prod.fst h)
  let Q := {k : Sym2 B // k≠aTag ∧ k≠bTag}
  let σ := Equiv.swap aTag bTag
  let p := seedSplitPivot i j
  obtain ⟨A,b,Ap,bp,L,R,lc,rc,Root,split,h,hC,h0,h1,hne,X,Y,xc,yc,meet,xy,yx,loop,G,Ga,Gl,Gr⟩ :=
    seed_source_regular_exchange_with_all_labels d dp dh i j ij
  let S : Set (ℝ × ℝ) := Icc 0 A ×ˢ Icc 0 (b^2)
  haveI : (𝓝[>] (0:ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have avo := seed_hzero_near_collision_avoiding d i j
  have good : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ),0<a ∧ a<A ∧ -((d i:ℂ)+d j)+(a:ℂ)∉seedHzeroBadSet d i := by
    filter_upwards [self_mem_nhdsWithin,(show ∀ᶠ a : ℝ in 𝓝 0,a<A from Iio_mem_nhds Ap).filter_mono
      nhdsWithin_le_nhds,avo.filter_mono nhdsWithin_le_nhds] with a aP aA av
    exact ⟨aP,aA,av aP⟩
  obtain ⟨a,ap,aA,aw⟩ := good.exists
  let w := t₀+a
  have ww : (w:ℂ)=-((d i:ℂ)+d j)+(a:ℂ) := by simp [w,t₀]
  refine ⟨w,ww ▸ aw,?_⟩
  dsimp only
  intro K Kg Test TestA
  let q : P := (seedHzeroMove d i (w:ℂ),0)
  let Z := seedSplitGauge d i j (w:ℂ)
  let u (t : I) : ℝ×ℝ := (a*(1-(t:ℝ)),b^2*(t:ℝ))
  let rates (a : ℝ) := seedMoveCoordinate s i (a:ℂ)
  have uC : Continuous u := by
    have c : Continuous ((↑) : I→ℝ) := continuous_subtype_val
    exact (continuous_const.mul (continuous_const.sub c)).prodMk (continuous_const.mul c)
  have u0 : u 0=(a,0) := by simp [u]
  have u1 : u 1=(0,b^2) := by simp [u]
  have sq : 0<b^2 := sq_pos_of_pos bp
  have uM (t : I) : u t∈S := by
    have l : 0≤(t:ℝ) := t.2.1
    have r : (t:ℝ)≤1 := t.2.2
    refine ⟨⟨mul_nonneg ap.le (sub_nonneg.mpr r),?_⟩,mul_nonneg sq.le l,?_⟩
    · exact (mul_le_of_le_one_right ap.le (by linarith)).trans aA.le
    · exact mul_le_of_le_one_right sq.le r
  have away (t : I) : 0<(u t).1 ∨ 0<(u t).2 := by
    by_cases e : (t:ℝ)=0
    · exact Or.inl (by simp [u,e,ap])
    · exact Or.inr (mul_pos sq (lt_of_le_of_ne t.2.1 (Ne.symm e)))
  let qA (t : I) : P := (rates (u t).1,((u t).2:ℂ))
  let qB (t : I) : P := (s,h (t:ℝ))
  let zA (t : I) := seedGlueTwoLabels aTag bTag (R (u t)) (L (u t)) 
    (fun r : Q=>G r (rates (u t).1,((u t).2:ℂ)))
  have rC : Continuous rates := by
    have c : Continuous (fun a : ℝ=> (a:ℂ) • (Pi.single i (1:ℂ):B→ℂ)) :=
      Complex.ofRealCLM.continuous.smul continuous_const
    exact continuous_const.add c
  have qcA : Continuous qA := (rC.comp (continuous_fst.comp uC)).prodMk
    (Complex.ofRealCLM.continuous.comp (continuous_snd.comp uC))
  have qcB : Continuous qB := continuous_const.prodMk (hC.comp continuous_subtype_val)
  have zo (t : I) (r : Q) : (G r (qA t)).1=(qA t).2 := congrArg Prod.fst ((Gr r).2 _ (uM t)).1
  have zbr (t : I) (r : Q) : (G r (qB t)).1=(qB t).2 := congrArg Prod.fst (Gl r t).2.1
  have zca : ∀ k,Continuous (fun t=>zA t k) := seed_glue_labels_continuous aTag bTag
    (R∘u) (L∘u) (fun r t=>G r (qA t))
    (continuous_iff_continuousOn_univ.mpr (rc.comp uC.continuousOn (fun t _=>uM t)))
    (continuous_iff_continuousOn_univ.mpr (lc.comp uC.continuousOn (fun t _=>uM t)))
    (fun r=>continuous_iff_continuousOn_univ.mpr ((Gr r).1.comp uC.continuousOn (fun t _=>uM t)))
  have PAt (t : I) (k : Sym2 B) :
      (zA t k).1=(qA t).2 ∧ seedHRegularAt D (p k) (qA t).1 (zA t k) := by
    obtain ⟨le,re,W⟩ := Root (u t) (uM t)
    obtain ⟨_,R1,R2⟩ := W (away t)
    have l : (L (u t)).1=(qA t).2 := congrArg Prod.fst le
    have r : (R (u t)).1=(qA t).2 := congrArg Prod.fst re
    by_cases ea : k=aTag
    · subst k
      change (seedGlueTwoLabels aTag bTag (R (u t)) (L (u t)) _ aTag).1=_ ∧
        seedHRegularAt D (seedGlueTwoLabels aTag bTag i i _ aTag) _ _
      rw [seedGlueTwoLabels_left,seedGlueTwoLabels_left]
      simpa only [zA,seedGlueTwoLabels_left] using (show (R (u t)).1=(qA t).2 ∧
        seedHRegularAt D i (qA t).1 (R (u t)) from ⟨r,R2⟩)
    · by_cases eb : k=bTag
      · subst k
        change (seedGlueTwoLabels aTag bTag (R (u t)) (L (u t)) _ bTag).1=_ ∧
          seedHRegularAt D (seedGlueTwoLabels aTag bTag i i _ bTag) _ _
        rw [seedGlueTwoLabels_right _ _ ab,seedGlueTwoLabels_right _ _ ab]
        simpa only [zA,seedGlueTwoLabels_right _ _ ab] using (show (L (u t)).1=(qA t).2 ∧
          seedHRegularAt D i (qA t).1 (L (u t)) from ⟨l,R1⟩)
      · let k' : Q := ⟨k,ea,eb⟩
        change (seedGlueTwoLabels aTag bTag (R (u t)) (L (u t)) _ k'.1).1=_ ∧
          seedHRegularAt D (seedGlueTwoLabels aTag bTag i i _ k'.1) _ _
        rw [seedGlueTwoLabels_other,seedGlueTwoLabels_other]
        change _ ∧ seedHRegularAt D (seedSymInf k'.1) (qA t).1
          (seedGlueTwoLabels aTag bTag (R (u t)) (L (u t)) _ k'.1)
        rw [seedGlueTwoLabels_other]
        exact ⟨zo t k',((Gr k').2 _ (uM t)).2⟩
  have rq0 : qA 0=q := by
    change (rates (u 0).1,((u 0).2:ℂ))=_
    rw [u0]
    exact Prod.ext (by
      change rates a=seedHzeroMove d i (w:ℂ)
      rw [ww]
      exact seed_collision_move_eq_hzero_move d i j a) Complex.ofReal_zero
  have rw0 : qB 0=qA 1 := by simp [qA,qB,u1,rates,seedMoveCoordinate,h0,Complex.ofReal_pow]
  have rw1 : qB 1=qA 1 := by simp [qA,qB,u1,rates,seedMoveCoordinate,h0,h1,Complex.ofReal_pow]
  have Z0 : zA 0=Z := by
    have aM : a∈Icc 0 A := ⟨ap.le,aA.le⟩
    obtain ⟨ls,rs⟩ := split a aM
    funext k
    by_cases ea : k=aTag
    · subst k
      change seedGlueTwoLabels aTag bTag (R (u 0)) (L (u 0)) _ aTag =
        (if aTag=bTag then seedPivotRenormalize i (seedHzeroLabeledLift d i aTag (w:ℂ))
          else seedHzeroLabeledLift d i aTag (w:ℂ))
      rw [seedGlueTwoLabels_left,if_neg ab,u0,rs]
      have rate : seedHzeroMove d i (w:ℂ) i=(w:ℂ) := by simp [seedHzeroMove]
      have il : seedSymInf aTag=i := min_self i
      have iu : seedSymSup aTag=i := max_self i
      have kR : seedHzeroLabeledLift d i aTag (w:ℂ)=
          ((0:ℂ),-(w:ℂ)*(d i:ℂ)-(d i:ℂ)^2,(w:ℂ),Pi.single i 1) := by
        simp only [seedHzeroLabeledLift,il,iu,if_true,rate]
      rw [kR,ww]
    · by_cases eb : k=bTag
      · subst k
        change seedGlueTwoLabels aTag bTag (R (u 0)) (L (u 0)) _ bTag=
          (if bTag=bTag then seedPivotRenormalize i (seedHzeroLabeledLift d i bTag (w:ℂ))
            else seedHzeroLabeledLift d i bTag (w:ℂ))
        rw [seedGlueTwoLabels_right _ _ ab,if_pos rfl,u0,ls,
          (seed_hzero_ij_label_orient_pivot d dp i j ij (w:ℂ) (ww ▸ aw)).2]
        have rte : seedHzeroMove d i (w:ℂ) i=(w:ℂ) := by simp [seedHzeroMove]
        have rtj : seedHzeroMove d i (w:ℂ) j=(d j:ℂ) := by simp [seedHzeroMove,Function.update_of_ne ij.symm]
        have sj : s j=(d j:ℂ) := by simp [s,seedCollisionRealRates,Function.update_of_ne ij.symm]
        let t : ℂ := -(D i+D j)
        change ((0:ℂ),D i*D j,t,((Pi.single i (1:ℂ)+Pi.single j ((a:ℂ)/(t-s j))):B→ℂ)) =
          (0,D i*D j,t,((Pi.single i (1:ℂ)+Pi.single j
            (-(t-seedHzeroMove d i (w:ℂ) i)/(t-seedHzeroMove d i (w:ℂ) j))):B→ℂ))
        rw [rte,rtj,sj,ww,show -(t-(-((d i:ℂ)+d j)+(a:ℂ)))=a by dsimp [t,D]; ring]
      · let k' : Q := ⟨k,ea,eb⟩
        change seedGlueTwoLabels aTag bTag (R (u 0)) (L (u 0)) _ k'.1=
          (if k=bTag then seedPivotRenormalize i (seedHzeroLabeledLift d i k (w:ℂ))
            else seedHzeroLabeledLift d i k (w:ℂ))
        rw [seedGlueTwoLabels_other,if_neg eb,u0]
        change G k' (rates a,((0:ℝ):ℂ))=seedHzeroLabeledLift d i k (w:ℂ)
        rw [Complex.ofReal_zero,ww]
        exact Ga k' a aM
  have F0 : seedHFamilyGerm D p (qA 0) (zA 0) K := by rw [rq0,Z0]; exact Kg
  have ip : ∀ k,p (σ k)=p k := seed_glue_labels_preserved aTag bTag ab i (fun u=>seedSymInf u.1)
  have aux (U V : ℝ→E) (uc : Continuous U) (vc : Continuous V)
      (Mu : U 0=R (0,b^2)) (Mv : V 0=L (0,b^2)) (Xu : U 1=V 0) (Xv : V 1=U 0)
      (Ur : ∀ t,(U t).1=h t ∧ seedHRegularAt D i s (U t))
      (Vr : ∀ t,(V t).1=h t ∧ seedHRegularAt D i s (V t)) :
      (Test∘K =ᶠ[𝓝 q] 0) ↔ (Test∘(fun a k=>K a (σ k)) =ᶠ[𝓝 q] 0) := by
    let zB (t : I) := seedGlueTwoLabels aTag bTag (U (t:ℝ)) (V (t:ℝ)) (fun r : Q=>G r (qB t))
    have zcb : ∀ k,Continuous (fun t=>zB t k) := seed_glue_labels_continuous aTag bTag _ _ _
      (uc.comp continuous_subtype_val) (vc.comp continuous_subtype_val)
      (fun r=>(Gl r 0).1.comp continuous_subtype_val)
    have PBt (t : I) (k : Sym2 B) :
        (zB t k).1=(qB t).2 ∧ seedHRegularAt D (p k) (qB t).1 (zB t k) := by
      by_cases ea : k=aTag
      · subst k
        change (seedGlueTwoLabels aTag bTag (U (t:ℝ)) (V (t:ℝ)) _ aTag).1=_ ∧
          seedHRegularAt D (seedGlueTwoLabels aTag bTag i i _ aTag) _ _
        rw [seedGlueTwoLabels_left,seedGlueTwoLabels_left]
        simpa only [zB,seedGlueTwoLabels_left,qB] using Ur (t:ℝ)
      · by_cases eb : k=bTag
        · subst k
          change (seedGlueTwoLabels aTag bTag (U (t:ℝ)) (V (t:ℝ)) _ bTag).1=_ ∧
            seedHRegularAt D (seedGlueTwoLabels aTag bTag i i _ bTag) _ _
          rw [seedGlueTwoLabels_right _ _ ab,seedGlueTwoLabels_right _ _ ab]
          simpa only [zB,seedGlueTwoLabels_right _ _ ab,qB] using Vr (t:ℝ)
        · let k' : Q := ⟨k,ea,eb⟩
          change (seedGlueTwoLabels aTag bTag (U (t:ℝ)) (V (t:ℝ)) _ k'.1).1=_ ∧
            seedHRegularAt D (seedGlueTwoLabels aTag bTag i i _ k'.1) _ _
          rw [seedGlueTwoLabels_other,seedGlueTwoLabels_other]
          change _ ∧ seedHRegularAt D (seedSymInf k'.1) (qB t).1
            (seedGlueTwoLabels aTag bTag (U (t:ℝ)) (V (t:ℝ)) _ k'.1)
          rw [seedGlueTwoLabels_other]
          exact ⟨zbr t k',(Gl k' t).2.2⟩
    have zm : zB 0=zA 1 := by simp [zA,zB,u1,qB,qA,rates,seedMoveCoordinate,Mu,Mv,h0,Complex.ofReal_pow]
    have ze : zB 1=zA 1∘σ := by
      have endLink : (fun r : Q=>G r (qB 1))=(fun r : Q=>G r (qB 0)) := by rw [rw1,rw0]
      change seedGlueTwoLabels aTag bTag (U (1:ℝ)) (V (1:ℝ)) (fun r : Q=>G r (qB 1))=_
      rw [Xu,Xv,endLink,seed_glue_labels_exchange _ _ ab]
      exact congrArg (fun f : Sym2 B→E=>f∘σ) zm
    have R := seed_regular_germ_splice_exchange D p σ ip qA qB zA zB qcA qcB zca zcb
      (fun t k=>(PAt t k).1) (fun t k=>(PBt t k).1) (fun t k=>(PAt t k).2) (fun t k=>(PBt t k).2)
      rw0 rw1 zm ze K F0 Test TestA
    rwa [rq0] at R
  have xR (t : ℝ) : (X t).1=h t ∧ seedHRegularAt D i s (X t) := ⟨congrArg Prod.fst (loop t).2.1,(loop t).2.2.2.1⟩
  have yR (t : ℝ) : (Y t).1=h t ∧ seedHRegularAt D i s (Y t) := ⟨congrArg Prod.fst (loop t).2.2.1,(loop t).2.2.2.2⟩
  rcases meet with M|M
  · exact aux Y X yc xc M.2 M.1 yx xy yR xR
  · exact aux X Y xc yc M.2 M.1 xy yx xR yR

#print axioms seed_source_split_base_analytic_transposition
end
end LeanSuite.PPTSlot
