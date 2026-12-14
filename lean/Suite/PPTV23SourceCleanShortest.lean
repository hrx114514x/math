import Suite.PPTV23SourceCleanMass
import Suite.PPTV23UniformCleanShortestMaps

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {n leaves : ℕ} {A : Type} [Fintype A] [DecidableEq A]
local notation "W" => sourceWalkVertex n leaves
local notation "I" => Fin (n+1)
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M

def sourceCleanFull (K : ℕ) (q : W→W→ℝ) (F R : L) (c : ℝ) (i j : W) : L :=
  (cleanUniformizedRate q sourceWalkIsReset c i j:ℂ)•cleanUniformizedChannel (sourceWalkChannel K F R) i j

def sourceCleanMain (K : ℕ) (q : W→W→ℝ) (F R : L) (c : ℝ) (i j : I) : L :=
  sourceCleanFull K q F R c (.inl i) (.inl j)

theorem cleanFull_no_leaf (K : ℕ) (q : W→W→ℝ) (F R : L) (c : ℝ)
    (i : I) (j : I×Fin leaves) : sourceCleanFull K q F R c (.inl i) (.inr j)=0 := by
  simp [sourceCleanFull,cleanUniformizedRate,sourceWalkIsReset]

theorem cleanFull_path_main (K : ℕ) (q : W→W→ℝ) (F R : L) (c : ℝ) (s : ℕ) (i : I) :
    (∀ j : I×Fin leaves,stepPathBlocks (sourceCleanFull K q F R c) s (.inl i) (.inr j)=0) ∧
    (∀ j,stepPathBlocks (sourceCleanFull K q F R c) s (.inl i) (.inl j)=
      stepPathBlocks (sourceCleanMain K q F R c) s i j) := by
  induction s with
  | zero => simp [stepPathBlocks]
  | succ s ih =>
    constructor
    · intro j
      simp only [stepPathBlocks,Fintype.sum_sum_type,cleanFull_no_leaf,LinearMap.zero_comp,ih.1,LinearMap.comp_zero,
        Finset.sum_const_zero,add_zero]
    · intro j
      simp only [stepPathBlocks,Fintype.sum_sum_type,ih.1,ih.2,LinearMap.comp_zero,Finset.sum_const_zero,add_zero,sourceCleanMain]

theorem cleanMain_no_shortcut (K : ℕ) (δ μ ν c : ℝ) (F R : L) (i j : I) (h : i.val+1<j.val) :
    sourceCleanMain K (sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν) F R c i j=0 := by
  have ne : i≠j := fun e => by subst j; omega
  have ad : ¬sourcePathAdjacent i j := by rintro (p|p) <;> omega
  simp [sourceCleanMain,sourceCleanFull,cleanUniformizedRate,sourceWalkIsReset,sourceWalkRate,ne,ad]

theorem cleanMain_forward (K : ℕ) (δ μ ν c : ℝ) (F R : L) (i j : I) (h : i.val+1=j.val) :
    sourceCleanMain K (sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν) F R c i j =
    ((δ/c:ℝ):ℂ)•(if K∣j.val then F else LinearMap.id) := by
  have ne : i≠j := fun e => by subst j; omega
  have ad : sourcePathAdjacent i j := Or.inl h
  have b : j.val+1≠i.val := by omega
  simp [sourceCleanMain,sourceCleanFull,cleanUniformizedRate,sourceWalkIsReset,sourceWalkRate,ne,ad,
    cleanUniformizedChannel,sourceWalkChannel,h,b]

theorem add_one_div_of_mark (K n : ℕ) (h : 0<K) :
    (n+1)/K=n/K+if K∣(n+1) then 1 else 0 := by
  have eq := Nat.mod_add_div n K
  have old : n+1=(n%K+1)+K*(n/K) := by omega
  have mm : n%K+1≤K := by have e := Nat.mod_lt n h; omega
  by_cases e : n%K+1=K
  · have z : K∣n+1 := by
      refine ⟨n/K+1,?_⟩
      rw [old,e,Nat.mul_add,Nat.mul_one,add_comm]
    conv_lhs => rw [old,Nat.add_mul_div_left _ _ h,e,Nat.div_self h]
    simp [z,Nat.add_comm]
  · have l : n%K+1<K := lt_of_le_of_ne mm e
    have zz : ¬K∣n+1 := by
      intro q
      have mod := Nat.mod_eq_zero_of_dvd q
      rw [old,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l] at mod
      omega
    conv_lhs => rw [old,Nat.add_mul_div_left _ _ h,Nat.div_eq_of_lt l,zero_add]
    simp [zz]

theorem ordered_designated_forward (K : ℕ) (hk : 0<K) (F : L) (m : ℕ) :
    orderedForwardMaps (fun j => if K∣j then F else LinearMap.id) 0 m=mapPower0 F (m/K) := by
  induction m with
  | zero => simp [orderedForwardMaps,mapPower0]
  | succ m ih =>
    rw [orderedForwardMaps,ih,add_one_div_of_mark K m hk]
    simp only [zero_add]
    split <;> simp_all [mapPower0,LinearMap.id_comp]

theorem source_clean_minimal_late (K : ℕ) (hk : 0<K) (δ μ ν c : ℝ) (F R : L) :
    let q : W→W→ℝ := sourceWalkRate δ μ ν
    stepPathBlocks (sourceCleanFull K q F R c) n (.inl 0) (.inl (Fin.last n)) =
      ((δ/c:ℝ):ℂ)^n•mapPower0 F (n/K) := by
  dsimp only
  rw [(cleanFull_path_main K _ F R c n 0).2]
  rw [finite_clean_shortest_exact _ (fun j => if K∣j then F else LinearMap.id) _
    (cleanMain_no_shortcut K δ μ ν c F R) (cleanMain_forward K δ μ ν c F R) n 0 (Fin.last n) (by simp)]
  simpa using congrArg (fun T : L => ((δ/c:ℝ):ℂ)^n•T) (ordered_designated_forward K hk F n)

#print axioms source_clean_minimal_late
end
end LeanSuite.PPTSlot
