import Suite.MatroidV10CriticalRankSet
import Mathlib.Data.Finset.Max

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-- Finite, exact layer-cake comparison. With J=0 this is weighted
    Hall-to-objective transfer; with J=1 it bounds the rounding loss
    from all prefix cardinality constraints at once. -/
theorem finite_superlevel_comparison (F : Finset A) (G : Finset B)
    (u : A → ℝ) (v : B → ℝ) (J : ℝ) (hJ : 0≤J)
    (p : A → ℝ) (q : B → ℝ) (M : ℝ) (hM : 0≤M)
    (hp : ∀ a∈F, 0≤p a ∧ p a≤M) (hq : ∀ b∈G, 0≤q b ∧ q b≤M)
    (h : ∀ t, 0<t →
      (∑ a ∈ F.filter (fun a => t≤p a),u a) ≤ (∑ b ∈ G.filter (fun b => t≤q b),v b)+J) :
    (∑ a ∈ F,p a*u a) ≤ (∑ b ∈ G,q b*v b)+M*J := by
  classical
  let levels (p : A → ℝ) (q : B → ℝ) :=
    ((F.filter (fun a => 0<p a)).image p) ∪ ((G.filter (fun b => 0<q b)).image q)
  have aux (n : ℕ) :
      ∀ p q M, (levels p q).card=n → 0≤M →
        (∀ a∈F,0≤p a ∧ p a≤M) → (∀ b∈G,0≤q b ∧ q b≤M) →
        (∀ t,0<t → (∑ a ∈ F.filter (fun a => t≤p a),u a) ≤
          (∑ b ∈ G.filter (fun b => t≤q b),v b)+J) →
        (∑ a ∈ F,p a*u a) ≤ (∑ b ∈ G,q b*v b)+M*J := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p q M hn hM hp hq h
      by_cases he : (levels p q).Nonempty
      · let m := (levels p q).min' he
        have hm : m∈levels p q := Finset.min'_mem _ _
        have hLim (x : ℝ) (hx : x∈levels p q) : 0<x ∧ x≤M := by
          rcases Finset.mem_union.mp hx with hA|hB
          · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
            exact ⟨(Finset.mem_filter.mp ha).2,(hp a (Finset.mem_filter.mp ha).1).2⟩
          · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hB
            exact ⟨(Finset.mem_filter.mp hb).2,(hq b (Finset.mem_filter.mp hb).1).2⟩
        have hm0 := (hLim _ hm).1
        have hmM := (hLim _ hm).2
        have hP (a : A) (ha : a∈F) (h0 : 0<p a) : m≤p a :=
          Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨a,Finset.mem_filter.mpr ⟨ha,h0⟩,rfl⟩))
        have hQ (b : B) (hb : b∈G) (h0 : 0<q b) : m≤q b :=
          Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨b,Finset.mem_filter.mpr ⟨hb,h0⟩,rfl⟩))
        let p' (a : A) := max 0 (p a-m)
        let q' (b : B) := max 0 (q b-m)
        have hLt : (levels p' q').card<n := by
          have hSub : levels p' q'⊆((levels p q).erase m).image (fun w => w-m) := by
            intro w hw
            rcases Finset.mem_union.mp hw with hA|hB
            · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
              obtain ⟨haF,haP⟩ := Finset.mem_filter.mp ha
              have heq : p' a=p a-m := max_eq_right (by
                have ht := haP; dsimp [p'] at ht; rcases lt_max_iff.mp ht with hz|hz
                · exact False.elim (lt_irrefl _ hz)
                · exact hz.le)
              have hpos : m<p a := by rw [heq] at haP; exact sub_pos.mp haP
              refine Finset.mem_image.mpr ⟨p a,Finset.mem_erase.mpr ⟨hpos.ne',?_⟩,heq.symm⟩
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,
                Finset.mem_filter.mpr ⟨haF,hm0.trans hpos⟩,rfl⟩)
            · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hB
              obtain ⟨hbG,hbQ⟩ := Finset.mem_filter.mp hb
              have heq : q' b=q b-m := max_eq_right (by
                have ht := hbQ; dsimp [q'] at ht; rcases lt_max_iff.mp ht with hz|hz
                · exact False.elim (lt_irrefl _ hz)
                · exact hz.le)
              have hpos : m<q b := by rw [heq] at hbQ; exact sub_pos.mp hbQ
              refine Finset.mem_image.mpr ⟨q b,Finset.mem_erase.mpr ⟨hpos.ne',?_⟩,heq.symm⟩
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,
                Finset.mem_filter.mpr ⟨hbG,hm0.trans hpos⟩,rfl⟩)
          have hh := (Finset.card_le_card hSub).trans Finset.card_image_le
          rw [Finset.card_erase_of_mem hm,hn] at hh
          have h0 : 0<n := by rw [← hn]; exact Finset.card_pos.mpr he
          omega
        have hR (t : ℝ) (ht : 0<t) : (∑ a ∈ F.filter (fun a => t≤p' a),u a) ≤
            (∑ b ∈ G.filter (fun b => t≤q' b),v b)+J := by
          have h1 : F.filter (fun a => t≤p' a)=F.filter (fun a => t+m≤p a) := by
            ext a
            simp [p',le_max_iff,not_le.mpr ht,le_sub_iff_add_le]
          have h2 : G.filter (fun b => t≤q' b)=G.filter (fun b => t+m≤q b) := by
            ext b
            simp [q',le_max_iff,not_le.mpr ht,le_sub_iff_add_le]
          rw [h1,h2]
          exact h _ (add_pos ht hm0)
        have hRec := ih _ hLt p' q' (M-m) rfl (sub_nonneg.mpr hmM)
          (fun a ha => ⟨le_max_left _ _,max_le (sub_nonneg.mpr hmM) (sub_le_sub_right (hp a ha).2 _)⟩)
          (fun b hb => ⟨le_max_left _ _,max_le (sub_nonneg.mpr hmM) (sub_le_sub_right (hq b hb).2 _)⟩) hR
        have hStepP : (∑ a ∈ F,p a*u a) =
            (∑ a ∈ F,p' a*u a)+m*(∑ a ∈ F.filter (fun a => m≤p a),u a) := by
          rw [Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a ha
          by_cases h0 : 0<p a
          · simp only [if_pos (hP a ha h0),p',max_eq_right (sub_nonneg.mpr (hP a ha h0))]
            ring
          · have hZ : p a=0 := le_antisymm (le_of_not_gt h0) (hp a ha).1
            simp [p',hZ,not_le.mpr hm0,max_eq_left (neg_nonpos.mpr hm0.le)]
        have hStepQ : (∑ b ∈ G,q b*v b) =
            (∑ b ∈ G,q' b*v b)+m*(∑ b ∈ G.filter (fun b => m≤q b),v b) := by
          rw [Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro b hb
          by_cases h0 : 0<q b
          · simp only [if_pos (hQ b hb h0),q',max_eq_right (sub_nonneg.mpr (hQ b hb h0))]
            ring
          · have hZ : q b=0 := le_antisymm (le_of_not_gt h0) (hq b hb).1
            simp [q',hZ,not_le.mpr hm0,max_eq_left (neg_nonpos.mpr hm0.le)]
        rw [hStepP,hStepQ]
        have hAt := mul_le_mul_of_nonneg_left (h m hm0) hm0.le
        linarith only [hRec,hAt]
      · have hZP (a : A) (ha : a∈F) : p a=0 := by
          apply le_antisymm _ (hp a ha).1
          apply le_of_not_gt
          intro h0
          exact he ⟨p a,Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨a,Finset.mem_filter.mpr ⟨ha,h0⟩,rfl⟩)⟩
        have hZQ (b : B) (hb : b∈G) : q b=0 := by
          apply le_antisymm _ (hq b hb).1
          apply le_of_not_gt
          intro h0
          exact he ⟨q b,Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨b,Finset.mem_filter.mpr ⟨hb,h0⟩,rfl⟩)⟩
        have hLeft : (∑ a ∈ F,p a*u a)=0 :=
          Finset.sum_eq_zero (fun a ha => by rw [hZP a ha,zero_mul])
        have hRight : (∑ b ∈ G,q b*v b)=0 :=
          Finset.sum_eq_zero (fun b hb => by rw [hZQ b hb,zero_mul])
        rw [hLeft,hRight,zero_add]
        exact mul_nonneg hM hJ
  exact aux _ p q M rfl hM hp hq h

#print axioms finite_superlevel_comparison
end
end MatroidBounds
