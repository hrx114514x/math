import Suite.FranklV22YZS7Ledger
import Suite.FranklV22YZExteriorGram
namespace FranklV22YZS7LedgerSound
open Real Set Finset FranklV22YZS7Ledger
def pPad (t : PlaneTile) : ℚ := -t.margin/4
def pLo (t : PlaneTile) : ℚ := t.cl+pPad t
def pHi (t : PlaneTile) : ℚ := (if t.ch≤0 then 0 else t.ch)+pPad t
theorem choose_actual_tile (l : ℚ) (ts : List PlaneTile) (H : tilePartition l ts=true)
    (a : ℝ) (ha : (l:ℝ)≤a) (ha' : a<2/5) :
    ∃ t∈ts, tileCheck t=true ∧ (t.left:ℝ)≤a ∧ a≤(t.right:ℝ) := by
  induction ts generalizing l with
  | nil =>
    simp [tilePartition] at H
    rw [H] at ha
    norm_num at ha
    exact False.elim ((not_le_of_gt ha') ha)
  | cons t ts ih =>
    simp only [tilePartition,Bool.and_eq_true,decide_eq_true_eq] at H
    obtain ⟨⟨T,P⟩,rest⟩ := H
    by_cases X : a≤(t.right:ℝ)
    · exact ⟨t,by simp,P,by simpa [T] using ha,X⟩
    · obtain ⟨z,hz,C,zl,zr⟩ := ih t.right rest (le_of_not_ge X)
      exact ⟨z,List.mem_cons_of_mem _ hz,C,zl,zr⟩

def mRef (t : PlaneTile) : ℚ := if pLo t≤0 then 61135/100000 else 1
theorem tileCheck_parts (t : PlaneTile) (H : tileCheck t=true) :
  (0≤t.left ∧ t.left<t.right ∧ t.right≤2/5 ∧ 0<pPad t ∧ 0≤t.lam) ∧
  (t.weights.all (fun (i,w)=>decide (i≤officialParams.length ∧ 0≤w)))=true ∧
  (t.weights.map Prod.snd).sum=1 ∧
  t.lam*(295/1000)+pLo t*(mRef t-t.left)+pHi t*t.left<0 ∧
  t.lam*(295/1000)+pLo t*(mRef t-t.right)+pHi t*t.right<0 := by
  change ((decide (0≤t.left ∧ t.left<t.right ∧ t.right≤2/5 ∧ 0<pPad t ∧ 0≤t.lam) &&
    t.weights.all (fun (i,w)=>decide (i≤officialParams.length ∧ 0≤w))) &&
    decide ((t.weights.map Prod.snd).sum=1 ∧
      t.lam*(295/1000)+pLo t*(mRef t-t.left)+pHi t*t.left<0 ∧
      t.lam*(295/1000)+pLo t*(mRef t-t.right)+pHi t*t.right<0)) = true at H
  rw [Bool.and_eq_true,Bool.and_eq_true] at H
  exact ⟨of_decide_eq_true H.1.1,H.1.2,of_decide_eq_true H.2⟩

theorem actual_ledger_budget (t : PlaneTile) (H : tileCheck t=true) (m e a : ℝ)
    (hm : m∈Icc (0.61135:ℝ) 1) (he : e≤0.295)
    (ha : (t.left:ℝ)≤a) (ha' : a≤(t.right:ℝ)) :
    (t.lam:ℝ)*e+(pLo t:ℝ)*(m-a)+(pHi t:ℝ)*a<0 := by
  obtain ⟨⟨_,_,_,_,L⟩,_,_,B,C⟩ := tileCheck_parts t H
  have L0 : 0≤(t.lam:ℝ) := Rat.cast_nonneg.mpr L
  let b : ℚ := mRef t
  have EN := mul_le_mul_of_nonneg_left he L0
  have MV : (pLo t:ℝ)*m≤(pLo t:ℝ)*(b:ℝ) := by
    unfold b mRef
    split_ifs with J
    · have J' : (pLo t:ℝ)≤0 := Rat.cast_nonpos.mpr J
      norm_num
      exact mul_le_mul_of_nonpos_left (by linarith only [hm.1]) J'
    · have J' : 0≤(pLo t:ℝ) := Rat.cast_nonneg.mpr (le_of_not_ge J)
      norm_num
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hm.2 J'
  have B' : (t.lam:ℝ)*(295/1000)+(pLo t:ℝ)*((b:ℝ)-(t.left:ℝ))+(pHi t:ℝ)*(t.left:ℝ)<0 := by
    have U := (Rat.cast_lt (K:=ℝ)).mpr B
    push_cast at U
    exact U
  have C' : (t.lam:ℝ)*(295/1000)+(pLo t:ℝ)*((b:ℝ)-(t.right:ℝ))+(pHi t:ℝ)*(t.right:ℝ)<0 := by
    have U := (Rat.cast_lt (K:=ℝ)).mpr C
    push_cast at U
    exact U
  norm_num at EN B' C'
  rcases le_or_gt 0 ((pHi t:ℝ)-(pLo t:ℝ)) with N|N
  · have T := mul_le_mul_of_nonneg_left ha' N
    nlinarith only [EN,MV,C',T]
  · have T := mul_le_mul_of_nonpos_left ha N.le
    nlinarith only [EN,MV,B',T]
#print axioms choose_actual_tile
#print axioms actual_ledger_budget
end FranklV22YZS7LedgerSound
