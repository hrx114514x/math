import Suite.MatroidV10PrivatePrefixLaw
import Suite.MatroidV10PrivateLayerCake

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {V G : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]

/-- Select the actual threshold prefixes of the slot masses. The deletion
    cost in every group is at most one plus its expected slot-weight loss. -/
theorem private_weighted_deletion_budget
    (r : Finset V → ℕ) (h0 : r ∅=0) (hCard : ∀ A,r A≤A.card)
    (hMono : ∀ ⦃A B⦄, A⊆B → r A≤r B)
    (hSub : ∀ A B,r (A∪B)+r (A∩B)≤r A+r B)
    (owner : V → G) (p : V → ℝ) (hp : ∀ v,0≤p v)
    (hpFeas : ∀ A,rankLoad p A≤r A) :
    ∃ (q : V → ℝ) (μ : Finset V → ℝ),
      (∀ v,0≤q v ∧ q v≤1-p v) ∧
      Critical.Law (fun D => r (Finset.univ\D)=(Finset.univ\D).card ∧
        ∀ g, rankLoad p (D.filter (fun v => owner v=g)) ≤
          1+rankLoad (fun v => p v*(1-p v)) (Finset.univ.filter (fun v => owner v=g))) μ ∧
      ∀ v,Critical.marginal μ v=q v := by
  classical
  let slots (g : G) := (Finset.univ : Finset V).filter (fun v => owner v=g)
  let pref (g : G) (i : Option V) :=
    match i with
    | none => ∅
    | some v => (slots g).filter (fun w => p v≤p w)
  have hNest (g : G) (i j : Option V) : pref g i⊆pref g j ∨ pref g j⊆pref g i := by
    cases i with
    | none => exact Or.inl (Finset.empty_subset _)
    | some a =>
      cases j with
      | none => exact Or.inr (Finset.empty_subset _)
      | some b =>
        rcases le_total (p a) (p b) with h|h
        · exact Or.inr (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
            h.trans (Finset.mem_filter.mp hv).2⟩)
        · exact Or.inl (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
            h.trans (Finset.mem_filter.mp hv).2⟩)
  obtain ⟨q,μ,hq,hlaw,hMarg⟩ := private_prefix_deletion_law r h0 hCard hMono hSub owner pref
    (fun _ => ⟨none,rfl⟩) hNest p hp hpFeas
  refine ⟨q,μ,hq,⟨hlaw.1,hlaw.2.1,?_⟩,hMarg⟩
  intro D hD
  obtain ⟨hInd,hQuota⟩ := hlaw.2.2 D hD
  refine ⟨hInd,?_⟩
  intro g
  let F := D.filter (fun v => owner v=g)
  have hP1 (v : V) : p v≤1 := by
    have h := hpFeas {v}
    have h1 : (r {v}:ℝ)≤1 := by exact_mod_cast (show r {v}≤1 by simpa using hCard {v})
    exact (by simpa [rankLoad] using h : p v≤r {v}).trans h1
  have hLevel (t : ℝ) (_ : 0<t) :
      (∑ v ∈ F.filter (fun v => t≤p v),(1:ℝ)) ≤ (∑ v ∈ (slots g).filter (fun v => t≤p v),q v)+1 := by
    let A := (slots g).filter (fun v => t≤p v)
    have hFA : F.filter (fun v => t≤p v) = F∩A := by
      ext v
      simp only [F,A,slots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
      tauto
    by_cases hNe : A.Nonempty
    · let levels := A.image p
      have hL : levels.Nonempty := hNe.image _
      let w := levels.min' hL
      obtain ⟨a,ha,haW⟩ := Finset.mem_image.mp (Finset.min'_mem levels hL)
      have hA : A=pref g (some a) := by
        ext v
        change v∈A ↔ v∈(slots g).filter (fun v => p a≤p v)
        constructor
        · intro hv
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,by
            rw [haW]
            exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)⟩
        · intro hv
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
            (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hv).2⟩
      have hNat : (F∩A).card ≤ ⌈rankLoad q A⌉₊ := by rw [hA]; exact hQuota g (some a)
      have hReal : ((F∩A).card:ℝ) ≤ (⌈rankLoad q A⌉₊:ℝ) := by exact_mod_cast hNat
      have hCeil : (⌈rankLoad q A⌉₊:ℝ)<rankLoad q A+1 :=
        Nat.ceil_lt_add_one (Finset.sum_nonneg (fun v _ => (hq v).1))
      rw [hFA]
      simpa only [rankLoad,Finset.sum_const,nsmul_eq_mul,mul_one] using hReal.trans hCeil.le
    · have hA := Finset.not_nonempty_iff_eq_empty.mp hNe
      rw [hFA,hA,Finset.inter_empty,Finset.sum_empty]
      change (0:ℝ) ≤ (∑ v ∈ A,q v)+1
      simp [hA]
  have hMass := finite_superlevel_comparison F (slots g) (fun _ => 1) q 1 zero_le_one p p 1
    zero_le_one (fun v _ => ⟨hp v,hP1 v⟩) (fun v _ => ⟨hp v,hP1 v⟩) hLevel
  have hUp : (∑ v ∈ slots g,p v*q v)≤∑ v ∈ slots g,p v*(1-p v) :=
    Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hq v).2 (hp v))
  change rankLoad p F≤1+rankLoad (fun v => p v*(1-p v)) (slots g)
  simp only [mul_one,one_mul] at hMass
  unfold rankLoad
  linarith only [hMass,hUp]

#print axioms private_weighted_deletion_budget
end
end MatroidBounds
