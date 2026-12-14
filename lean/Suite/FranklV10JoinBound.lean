import Suite.FranklV10JoinUnion
import Suite.FranklV10AbsenceFamily

namespace FranklV10JoinBound
open Finset Real FranklThreshold FranklIndependentQueries FranklV10RowGrid FranklV10HeadAccounting
  FranklV10JoinRectangle FranklV10JoinUnion FranklPivotPrice
open scoped Classical
noncomputable section

variable {L T : Type*} [Fintype L] [DecidableEq L] [Fintype T] [DecidableEq T]
variable {I : L → Type*} [∀ l,Fintype (I l)] [∀ l,DecidableEq (I l)]

def privateElement [Nonempty T] (n : ∀ l,I l→ℕ) (F : ∀ l,G (n l)→Finset T)
    (hF : ∀ l x y,F l (x⊔y)=F l x∪F l y) (hInj : ∀ l,Function.Injective (F l))
    (a : Head (Sigma I)) : T :=
  if ha : a∈heads (allSizes n) then Classical.choose
    (FranklJoinGrid.single_axis_cut (n a.1.1) (F a.1.1) (hF a.1.1) (hInj a.1.1) a.1.2 (a.2-1)
      (by obtain ⟨h₁,h₂⟩ := mem_heads.mp ha; change a.2<n a.1.1 a.1.2+1 at h₂; omega))
  else Classical.choice ‹Nonempty T›

theorem private_spec [Nonempty T] {n : ∀ l,I l→ℕ} {F : ∀ l,G (n l)→Finset T}
    (hF : ∀ l x y,F l (x⊔y)=F l x∪F l y) (hInj : ∀ l,Function.Injective (F l))
    {a : Head (Sigma I)} (ha : a∈heads (allSizes n)) :
    ∀ x : G (n a.1.1),privateElement n F hF hInj a∉F a.1.1 x ↔ (x a.1.2).val≤a.2-1 := by
  rw [privateElement,dif_pos ha]
  have hk : a.2-1<n a.1.1 a.1.2 := by
    obtain ⟨h₁,h₂⟩ := mem_heads.mp ha
    change a.2<n a.1.1 a.1.2+1 at h₂
    omega
  exact Classical.choose_spec
    (FranklJoinGrid.single_axis_cut (n a.1.1) (F a.1.1) (hF a.1.1) (hInj a.1.1) a.1.2 (a.2-1) hk)

def partnerAbsence (n : ∀ l,I l→ℕ) (F : ∀ l,G (n l)→Finset T)
    (l : L) (t : T) := ∏ k ∈ univ.erase l, (1-frequency (F k) t)

theorem private_visibility {n : ∀ l,I l→ℕ} {F : ∀ l,G (n l)→Finset T}
    (hF : ∀ l x y,F l (x⊔y)=F l x∪F l y) {l : L} {i : I l} {k : ℕ} {t : T}
    (hk : k<n l i) (ht : ∀ x : G (n l),t∉F l x ↔ (x i).val≤k)
    (hp : t∈allPossible n F) :
    visibility (allSizes n) (⟨l,i⟩ : Sigma I) (joinedThreshold n F hF t) =
      partnerAbsence n F l t := by
  let j : Sigma I := ⟨l,i⟩
  let g : Sigma I → ℝ := fun p => if p=j then 1 else
    ((joinedThreshold n F hF t p:ℕ):ℝ)/(allSizes n p)
  have he : visibility (allSizes n) j (joinedThreshold n F hF t) = ∏ p, g p := by
    unfold visibility
    rw [← univ.prod_erase_mul g (mem_univ j)]
    have hg : g j=1 := by simp [g]
    rw [hg,mul_one]
    apply prod_congr rfl
    intro p hp
    simp [g,ne_of_mem_erase hp]
  rw [he,show (univ : Finset (Sigma I))=(univ : Finset L).sigma (fun l => univ) by ext p; simp,
    prod_sigma]
  unfold partnerAbsence
  rw [← univ.prod_erase_mul (fun q => ∏ p : I q, g ⟨q,p⟩) (mem_univ l)]
  have hon : (∏ p : I l, g ⟨l,p⟩)=1 := by
    apply prod_eq_one
    intro p _
    by_cases hh : p=i
    · subst p; simp [g,j]
    · have hn : (⟨l,p⟩ : Sigma I)≠j := by
        intro h
        have hh' := Sigma.mk.inj h
        exact hh (eq_of_heq hh'.2)
      have hN : (sizes (n l) p:ℝ)≠0 := by unfold sizes; positivity
      have heq : joinedThreshold n F hF t ⟨l,p⟩=allSizes n ⟨l,p⟩ := by
        simp [joinedThreshold,private_bound_eq hF hk ht,allSizes,
          Function.update_of_ne hh,FranklJoinGrid.topPoint,value,sizes]
      dsimp only [g]
      rw [if_neg hn,heq]
      change (sizes (n l) p:ℝ)/(sizes (n l) p:ℝ)=1
      exact div_self hN
  rw [hon,mul_one]
  apply prod_congr rfl
  intro o ho
  have hn : o≠l := ne_of_mem_erase ho
  have hoP := ((mem_filter.mp hp).2 o)
  rw [frequency_of_rectangle (F o) t _ (fun x => bounds_spec hF o t hoP x)]
  apply prod_congr rfl
  intro b hb
  have hne : (⟨o,b⟩ : Sigma I)≠j := fun h => hn (congrArg Sigma.fst h)
  simp [g,hne,joinedThreshold,allSizes]

/-- Deterministic inequality (9), in a flattened dependent product of
arbitrarily many injective join images of finite-chain grids. -/
theorem join_image_union_lower_bound [Nonempty T] (n : ∀ l,I l→ℕ)
    (F : ∀ l,G (n l)→Finset T) (hF : ∀ l x y,F l (x⊔y)=F l x∪F l y)
    (hInj : ∀ l,Function.Injective (F l)) :
    (∑ a ∈ heads (allSizes n),harmonic a.2*
      partnerAbsence n F a.1.1 (privateElement n F hF hInj a)) ≤
      log (unionFamily n F).card := by
  let Q := allPossible n F
  let v := joinedThreshold n F hF
  let p := privateElement n F hF hInj
  let E := fun a : Head (Sigma I) => partnerAbsence n F a.1.1 (p a)
  let S := (heads (allSizes n)).filter (fun a => p a∈Q)
  have hV (a : Head (Sigma I)) (_ : a∈S) : admissible (allSizes n) (v (p a)) :=
    fun j => value_admissible (bounds n F hF j.1 (p a)) j.2
  have hw (a : Head (Sigma I)) (ha : a∈S) : p a∈Q ∧ v (p a) a.1=a.2 := by
    have ⟨hh,hp⟩ := mem_filter.mp ha
    have hr := mem_heads.mp hh
    have hk : a.2-1<n a.1.1 a.1.2 := by
      have hr' := hr.2
      change a.2<n a.1.1 a.1.2+1 at hr'
      omega
    refine ⟨hp,?_⟩
    change value (bounds n F hF a.1.1 (p a)) a.1.2 = a.2
    rw [private_bound_eq hF hk (private_spec hF hInj hh)]
    simp [value]
    omega
  have hE (a : Head (Sigma I)) (ha : a∈S) : E a≤visibility (allSizes n) a.1 (v (p a)) := by
    have ⟨hh,hp⟩ := mem_filter.mp ha
    have hr := mem_heads.mp hh
    have hk : a.2-1<n a.1.1 a.1.2 := by
      have h' := hr.2
      change a.2<n a.1.1 a.1.2+1 at h'
      omega
    have he := private_visibility hF hk (private_spec hF hInj hh) hp
    exact he.ge
  have hmain := FranklV10AbsenceFamily.grid_absence_selected_heads (univ : Finset T) Q v
    (allSizes n) (unionOf n F) (fun j => by unfold allSizes sizes; omega)
    (fun a _ j => value_admissible (bounds n F hF j.1 a) j.2)
    (subset_univ Q) (fun _ _ => subset_univ _) (fun x hx a _ => union_absence hF (mem_grid.mp hx))
    S (filter_subset _ _) p hw E hE
  rw [union_image_eq] at hmain
  have hs : (∑ a ∈ S,harmonic a.2*E a) =
      ∑ a ∈ heads (allSizes n),harmonic a.2*E a := by
    apply sum_subset (filter_subset _ _)
    intro a ha hnot
    have hp : ¬∀ l,possible n F l (p a) := by
      intro h
      exact hnot (mem_filter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    push_neg at hp
    obtain ⟨l,hl⟩ := hp
    have hx := private_spec hF hInj ha
    have hr := mem_heads.mp ha
    have hown : possible n F a.1.1 (p a) := by
      refine ⟨fun j => ⟨0,Nat.succ_pos _⟩,(hx _).mpr ?_⟩
      exact Nat.zero_le _
    have hne : l≠a.1.1 := by rintro rfl; exact hl hown
    have hzero : E a=0 := by
      unfold E partnerAbsence
      exact prod_eq_zero (mem_erase.mpr ⟨hne,mem_univ _⟩) (never_absent_fraction_zero hl)
    simp [hzero]
  rwa [hs] at hmain

end
end FranklV10JoinBound
#print axioms FranklV10JoinBound.join_image_union_lower_bound
