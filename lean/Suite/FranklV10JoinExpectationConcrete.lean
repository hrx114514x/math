import Suite.FranklV10ExpectedJoin
import Suite.FranklV10JoinBound
import Suite.FranklGapTelescoping

namespace FranklV10JoinExpectationConcrete
open Finset Real FranklThreshold FranklIndependentQueries FranklV10RowGrid FranklV10HeadAccounting
  FranklV10JoinRectangle FranklV10JoinUnion FranklV10JoinBound FranklPivotPrice FranklV10ExpectedJoin
open scoped Classical
noncomputable section

variable {B T J : Type*} [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T] [Nonempty T]
variable [Fintype J] [DecidableEq J]
variable {I : B → Type*} [∀ b,Fintype (I b)] [∀ b,DecidableEq (I b)]

abbrev Slot := Sigma (fun b : B => Head (I b))

def localSlots (n : ∀ b,I b→ℕ) (b : B) : Finset (Slot (I := I)) :=
  (heads (sizes (n b))).map (Function.Embedding.sigmaMk b)

def localWeight (_ : B) (s : Slot (I := I)) := harmonic s.2.2

def localWitness (n : ∀ b,I b→ℕ) (F : ∀ b,G (n b)→Finset T)
    (hF : ∀ b x y,F b (x⊔y)=F b x ∪ F b y) (hInj : ∀ b,Function.Injective (F b))
    (s : Slot (I := I)) : T :=
  if h : s.2∈heads (sizes (n s.1)) then Classical.choose
    (FranklJoinGrid.single_axis_cut (n s.1) (F s.1) (hF s.1) (hInj s.1) s.2.1 (s.2.2-1)
      (by obtain ⟨h₁,h₂⟩ := mem_heads.mp h; change s.2.2<n s.1 s.2.1+1 at h₂; omega))
  else Classical.choice ‹Nonempty T›

theorem localWitness_eq_joint (n : ∀ b,I b→ℕ) (F : ∀ b,G (n b)→Finset T)
    (hF : ∀ b x y,F b (x⊔y)=F b x ∪ F b y) (hInj : ∀ b,Function.Injective (F b))
    (x : J→B) (j : J) (a : Head (I (x j))) (ha : a∈heads (sizes (n (x j)))) :
    localWitness n F hF hInj ⟨x j,a⟩ =
      privateElement (fun j => n (x j)) (fun j => F (x j)) (fun j => hF (x j))
        (fun j => hInj (x j)) ⟨⟨j,a.1⟩,a.2⟩ := by
  have hb : (⟨⟨j,a.1⟩,a.2⟩ : Head (Sigma (fun j => I (x j)))) ∈
      heads (allSizes (fun j => n (x j))) := by
    have hh := mem_heads.mp ha
    exact mem_heads.mpr ⟨hh.1,hh.2⟩
  rw [localWitness,dif_pos ha,privateElement,dif_pos hb]

theorem local_sum_log_card (n : ∀ b,I b→ℕ) (F : ∀ b,G (n b)→Finset T)
    (hInj : ∀ b,Function.Injective (F b)) (b : B) :
    (∑ s ∈ localSlots n b,localWeight b s) =
      log ((univ.image (F b)).card:ℝ) := by
  rw [localSlots,sum_map,family_card _ (hInj b)]
  simp only [Nat.cast_prod]
  rw [log_prod _ _ (fun i _ => by unfold sizes; positivity)]
  rw [heads,sum_sigma]
  apply sum_congr rfl
  intro i _
  have hh := FranklGapTelescoping.harmonic_Ico_shift 1 (sizes (n b) i) 0 le_rfl
    (by unfold sizes; omega) le_rfl
  simpa [localWeight] using hh

theorem deterministic_if_sampled (n : ∀ b,I b→ℕ) (F : ∀ b,G (n b)→Finset T)
    (hF : ∀ b x y,F b (x⊔y)=F b x ∪ F b y) (hInj : ∀ b,Function.Injective (F b))
    (x : J→B) :
    (∑ j,∑ s ∈ localSlots n (x j),localWeight (x j) s*
      (∏ k ∈ univ.erase j, (1-frequency (F (x k)) (localWitness n F hF hInj s)))) ≤
      log (unionFamily (fun k => n (x k)) (fun k => F (x k))).card := by
  have hx := join_image_union_lower_bound (fun k => n (x k)) (fun k => F (x k))
    (fun k => hF (x k)) (fun k => hInj (x k))
  apply le_trans _ hx
  apply le_of_eq
  let N : (j : J) → I (x j) → ℕ := fun j => n (x j)
  let SS := ((univ : Finset J).sigma (fun j => heads (sizes (N j))))
  have hb : ∀ a∈SS, (⟨⟨a.1,a.2.1⟩,a.2.2⟩ : Head (Sigma (fun j => I (x j))))∈heads (allSizes N) := by
    intro a ha
    have hh := mem_heads.mp (mem_sigma.mp ha).2
    exact mem_heads.mpr ⟨hh.1,hh.2⟩
  let Z := fun a : Head (Sigma (fun j => I (x j))) => harmonic a.2*
    partnerAbsence N (fun k => F (x k)) a.1.1
      (privateElement N (fun k => F (x k)) (fun k => hF (x k)) (fun k => hInj (x k)) a)
  have hc : (∑ a ∈ SS,Z ⟨⟨a.1,a.2.1⟩,a.2.2⟩) =
    ∑ a ∈ heads (allSizes N),Z a := by
    apply sum_bij (fun a _ => ⟨⟨a.1,a.2.1⟩,a.2.2⟩)
    · exact hb
    · intro a _ b _ h
      cases a with
      | mk aj a =>
        cases a with
        | mk ai ak =>
          cases b with
          | mk bj b =>
            cases b with
            | mk bi bk =>
              cases h; rfl
    · intro a ha
      have hh := mem_heads.mp ha
      refine ⟨⟨a.1.1,⟨a.1.2,a.2⟩⟩,mem_sigma.mpr ⟨mem_univ _,mem_heads.mpr ⟨hh.1,hh.2⟩⟩,?_⟩
      cases a with
      | mk a k => cases a; rfl
    · intros; rfl
  rw [← hc,sum_sigma]
  apply sum_congr rfl
  intro j hj
  rw [localSlots,sum_map]
  apply sum_congr rfl
  intro a ha
  have hv : a∈heads (sizes (n (x j))) := ha
  change harmonic a.2*(∏ k ∈ univ.erase j, (1-frequency (F (x k)) (localWitness n F hF hInj ⟨x j,a⟩))) =
    Z ⟨⟨j,a.1⟩,a.2⟩
  rw [localWitness_eq_joint n F hF hInj x j a hv]
  rfl

/-- Finite-support iid version of the random union inequality (10), for independently
drawn injective join images. A common bound on expected presence can be chosen
as p=max_a E p_a, and J may have any finite number of copy slots. -/
theorem iid_join_images (n : ∀ b,I b→ℕ) (F : ∀ b,G (n b)→Finset T)
    (hF : ∀ b x y,F b (x⊔y)=F b x ∪ F b y) (hInj : ∀ b,Function.Injective (F b))
    (μ : B → ℝ) (hμ : ∀ b,0≤μ b) (hμ₁ : ∑ b,μ b=1) (p : ℝ)
    (hp : p≤1) (hP : ∀ t, (∑ b,μ b*frequency (F b) t)≤p) :
    (Fintype.card J:ℝ)*(1-p)^(Fintype.card J-1) *
      (∑ b,μ b*log ((univ.image (F b)).card:ℝ)) ≤
      ∑ x : J→B, productMass μ x*log (unionFamily (fun k => n (x k)) (fun k => F (x k))).card := by
  have ha (t : T) : 1-p ≤ partnerMean μ (fun b t => 1-frequency (F b) t) t := by
    unfold partnerMean
    simp_rw [mul_sub,mul_one]
    rw [sum_sub_distrib,hμ₁]
    exact sub_le_sub_left (hP t) 1
  have hh := iid_expected_lower_bound μ (fun b t => 1-frequency (F b) t)
    (localSlots n) localWeight (fun _ => localWitness n F hF hInj)
    (fun x : J→B => log (unionFamily (fun k => n (x k)) (fun k => F (x k))).card) p
    hμ (by
      intro b s h
      obtain ⟨a,ha,rfl⟩ := mem_map.mp h
      exact (harmonic_pos (by exact_mod_cast (mem_heads.mp ha).1)).le)
    hp ha (deterministic_if_sampled n F hF hInj)
  simpa only [local_sum_log_card n F hInj] using hh

end
end FranklV10JoinExpectationConcrete
#print axioms FranklV10JoinExpectationConcrete.iid_join_images
