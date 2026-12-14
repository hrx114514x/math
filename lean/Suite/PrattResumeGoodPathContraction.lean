import Suite.PrattResumeActualBlockDecompose
import Suite.PrattResumeActualBlockRow
import Suite.PrattResumeAttachActual
import Suite.PrattResumeActualAllPaths

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3300000

theorem pratt_actual_good_path_contraction (σ : ℕ) (b τ : ℝ) (hτ : 0≤τ) (hτ₂ : τ≤2)
    (h : ℕ→ℕ) (G : ℕ→Prop)
    (hG : ∀ q,G q→q.Prime ∧ 16≤Real.log (q:ℝ))
    (hTiny : ∀ q,G q→∀ W : Finset (List ℕ),
      (∀ w∈W,prattGoodPath G q w ∧ prattTinyWord b q w) →
      ((∑ w∈W,prattTinyWeight τ q w)≤
        (∑ w∈prattEarlyPart b h q W,prattTinyWeight τ q w)+2/Real.sqrt (Real.log (q:ℝ))) ∧
        (∑ w∈W,prattTinyWeight τ q w)≤Real.sqrt (Real.log (q:ℝ)))
    (hLong : ∀ q,G q→∀ T : Finset ℕ,
      (∀ m∈T,(m*q+1).Prime ∧ (Real.log (q:ℝ))^b<(m:ℝ)) →
      (∑ m∈T,prattLogWeight σ (m*q+1)/prattLogWeight σ q)≤1/64)
    (hAttach : ∀ q,G q→∀ W : Finset (List ℕ),
      (∀ w∈W,prattAttachWord b h q w ∧ prattGoodPath G q w) →
      (∑ w∈W,prattAttachTrueWeight q τ w)≤1/32) :
    ∀ q,G q→∀ W : Finset (List ℕ),(∀ w∈W,prattGoodPath G q w) →
      ∑ w∈W,prattTiltedWord σ τ q w≤2*Real.sqrt (Real.log (q:ℝ)) := by
  classical
  apply pratt_actual_all_path_mass σ τ b hτ G (fun q hq=>(hG q hq).1.one_lt) ?_
    (fun q hq W hw=>(hTiny q hq W hw).2)
  intro q hq W hW
  let M := W.image (fun w=>w.headD 0)
  let F (m : ℕ) := W.filter (fun w=>w.headD 0=m)
  let V (m : ℕ) := (F m).image List.tail
  have HW (w : List ℕ) (hw : w∈W) :
      (w.headD 0)::w.tail=w ∧ (Real.log (q:ℝ))^b<(w.headD 0:ℝ) ∧
      prattTinyWord b (w.headD 0*q+1) w.tail := by
    have H := (hW w hw).2
    cases w with
    | nil => exact False.elim H
    | cons m v => exact ⟨rfl,H.1,H.2⟩
  have Htail (m : ℕ) (v : List ℕ) (hv : v∈V m) :
      prattGoodPath G (m*q+1) v ∧ prattTinyWord b (m*q+1) v := by
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hwW,hwH⟩:=Finset.mem_filter.mp hw
    subst m
    refine ⟨?_,(HW w hwW).2.2⟩
    apply (pratt_good_concat_parts G q [w.headD 0] w.tail ?_).2
    change prattGoodPath G q (w.headD 0::w.tail)
    rw [(HW w hwW).1]
    exact (hW w hwW).1
  have Hr (m : ℕ) (hm : m∈M) : 2≤m ∧ G (m*q+1) ∧
      (Real.log (q:ℝ))^b<(m:ℝ) := by
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hm
    refine ⟨(hW w hw).1.1 _ ?_,?_,(HW w hw).2.1⟩
    · rw [←(HW w hw).1]
      exact List.mem_cons_self ..
    · have E : w.take 1=[w.headD 0] := by
        conv_lhs => arg 2; rw [←(HW w hw).1]
        rfl
      have hlen : 1≤w.length := by
        have H := congrArg List.length (HW w hw).1
        simp only [List.length_cons] at H
        omega
      have H := (hW w hw).1.2 1 hlen
      rw [E] at H
      exact H
  have HT : (∑ w∈W,prattTiltedWord σ τ q w) =
      ∑ m∈M,∑ v∈V m,prattTiltedWord σ τ q (m::v) := by
    rw [←Finset.sum_fiberwise_of_maps_to
      (show ∀ w∈W,w.headD 0∈M from fun w hw=>Finset.mem_image_of_mem _ hw)]
    apply Finset.sum_congr rfl
    intro m hm
    have HI : ∀ u∈F m,∀ v∈F m,u.tail=v.tail→u=v := by
      intro u hu v hv E
      obtain ⟨huW,huH⟩:=Finset.mem_filter.mp hu
      obtain ⟨hvW,hvH⟩:=Finset.mem_filter.mp hv
      calc
        u = m::u.tail := by rw [←huH,(HW u huW).1]
        _ = m::v.tail := by rw [E]
        _ = v := by rw [←hvH,(HW v hvW).1]
    change (∑ w∈F m,_) = ∑ v∈(F m).image List.tail,_
    rw [Finset.sum_image HI]
    apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨hwW,hwH⟩:=Finset.mem_filter.mp hw
    rw [←hwH,(HW w hwW).1]
  let Early (m : ℕ) := (prattEarlyPart b h (m*q+1) (V m)).erase []
  let J (m : ℕ) := (Early m).image (List.cons m)
  let S := M.biUnion J
  have hAttachS : (∑ w∈S,prattAttachTrueWeight q τ w)≤1/32 := by
    apply hAttach q hq S
    intro w hw
    obtain ⟨m,hm,hw⟩:=Finset.mem_biUnion.mp hw
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hw
    have hV := Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)
    have hV' := hV.1
    obtain ⟨p,hp,E⟩:=Finset.mem_image.mp hV'
    obtain ⟨hpW,hpH⟩:=Finset.mem_filter.mp hp
    refine ⟨⟨(hG q hq).1,m,v,rfl,(Hr m hm).1,(Hr m hm).2.2,Finset.ne_of_mem_erase hv,
      hV.2,fun i hi=>(hG _ ((Htail m v hV').1.2 i hi)).1⟩,?_⟩
    have H : p=m::v := by rw [←hpH,←E,(HW p hpW).1]
    rw [←H]
    exact (hW p hpW).1
  have hAttachSum : 
      (∑ m∈M,(1/(m:ℝ))*∑ v∈Early m,prattTinyWeight τ (m*q+1) v)≤1/32 := by
    have H : (∑ w∈S,prattAttachTrueWeight q τ w) =
        (∑ m∈M,(1/(m:ℝ))*∑ v∈Early m,prattTinyWeight τ (m*q+1) v) := by
      unfold S
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro m hm
        exact pratt_attach_group_sum_eq q m τ (Early m)
      · intro a ha b hb hab
        apply Finset.disjoint_left.mpr
        intro w hw hw'
        obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hw
        obtain ⟨v,_,H⟩:=Finset.mem_image.mp hw'
        exact hab (List.cons.inj H).1.symm
    exact H ▸ hAttachS
  rw [HT]
  exact pratt_actual_block_row σ b τ hτ hτ₂ h q (hG q hq).1.one_lt M V
    (fun m hm=>(Hr m hm).1) (fun m hm=>(hG _ (Hr m hm).2.1).2)
    (fun m hm w hw=>pratt_good_path_increasing (Htail m w hw).1)
    (fun m hm=>(hTiny _ (Hr m hm).2.1 (V m) (Htail m)).1)
    (hLong q hq M (fun m hm=>⟨(hG _ (Hr m hm).2.1).1,(Hr m hm).2.2⟩)) hAttachSum

#print axioms pratt_actual_good_path_contraction
end
end Pratt
