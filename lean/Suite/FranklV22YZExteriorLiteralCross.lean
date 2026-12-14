import Suite.FranklV22YZExteriorActualCross

namespace FranklV22YZExteriorActualCross
open Real Set Finset FranklV10MaskedCoarsen
open FranklV22YZWeightedCross (log_path weighted_cross_path)
open scoped BigOperators

noncomputable section
variable {Ω R H C : Type*} [Fintype Ω] [Fintype R] [Fintype H] [DecidableEq H]
  [Fintype C] [DecidableEq C]

abbrev Prefix (H : Type*) (n : ℕ) := H × (Fin n→Option Bool)

def readPrefix {n : ℕ} {A : Type*} (high : A→H) (bits : A→Fin n→Bool) (i : ℕ) (a : A) : Prefix H n :=
  (high a,fun j=>if j.val < i then some (bits a j) else none)

theorem prefix_next_iff {n : ℕ} {A B : Type*} (h₁ : A→H) (h₂ : B→H)
    (x₁ : A→Fin n→Bool) (x₂ : B→Fin n→Bool) (i : Fin n) (a : A) (b : B) :
    readPrefix h₁ x₁ (i.val+1) a=readPrefix h₂ x₂ (i.val+1) b ↔
      readPrefix h₁ x₁ i.val a=readPrefix h₂ x₂ i.val b ∧ x₁ a i=x₂ b i := by
  constructor
  · intro E
    have H : h₁ a=h₂ b := congrArg Prod.fst E
    have L (j : Fin n) := congrFun (congrArg Prod.snd E) j
    constructor
    · apply Prod.ext H
      funext j
      change (if j.val < i.val then some (x₁ a j) else none) =
        if j.val < i.val then some (x₂ b j) else none
      by_cases J : j.val < i.val
      · simpa [readPrefix,J,show j.val < i.val+1 by omega] using L j
      · simp [J]
    · simpa [readPrefix] using L i
  · rintro ⟨E,F⟩
    have H : h₁ a=h₂ b := congrArg Prod.fst E
    have L (j : Fin n) := congrFun (congrArg Prod.snd E) j
    apply Prod.ext H
    funext j
    change (if j.val < i.val+1 then some (x₁ a j) else none) =
      if j.val < i.val+1 then some (x₂ b j) else none
    by_cases J : j.val < i.val
    · have K : j < i := J
      simpa [readPrefix,J,K,show j.val < i.val+1 by omega] using L j
    · by_cases K : j.val=i.val
      · have EQ : j=i := Fin.ext K
        subst j
        simp [F]
      · have N : ¬ (j.val < i.val+1) := by omega
        simp [N]

def transProb {n : ℕ} (p : R→ℝ) (h : R→H) (x : R→Fin n→Bool)
    (i : Fin n) (P : Prefix H n) : ℝ :=
  forecast p (readPrefix h x i.val) (fun v=>x v i) P

theorem true_next_bit_mass {n : ℕ} (p : R→ℝ) (h : R→H) (x : R→Fin n→Bool)
    (hh : Ω→H) (xx : Ω→Fin n→Bool) (i : Fin n) (o : Ω) :
    bitMass p (readPrefix h x i.val) (fun v=>x v i) (readPrefix hh xx i.val o) (xx o i)=
    mass p (readPrefix h x (i.val+1)) (readPrefix hh xx (i.val+1) o) := by
  classical
  unfold bitMass mass fiberMass
  apply sum_congr
  · ext v
    simp only [mem_filter,mem_univ,true_and,prefix_next_iff]
    tauto
  · intro _ _
    rfl

theorem true_path_transition {n : ℕ} (p : R→ℝ) (hp : ∀ v,0≤p v) (h : R→H) (x : R→Fin n→Bool)
    (hh : Ω→H) (xx : Ω→Fin n→Bool) (i : Fin n) (o : Ω)
    (D : 0<mass p (readPrefix h x i.val) (readPrefix hh xx i.val o)) :
    bern (transProb p h x i (readPrefix hh xx i.val o)) (xx o i)=
    mass p (readPrefix h x (i.val+1)) (readPrefix hh xx (i.val+1) o)/
      mass p (readPrefix h x i.val) (readPrefix hh xx i.val o) := by
  apply (eq_div_iff D.ne').2
  rw [mul_comm,transProb,mass_times_forecast p _ _ hp,true_next_bit_mass]

theorem prefix_mass_positive {n : ℕ} (p : R→ℝ) (hp : ∀ v,0≤p v)
    (h : R→H) (x : R→Fin n→Bool) (hh : Ω→H) (xx : Ω→Fin n→Bool)
    (i : ℕ) (o : Ω) (S : ∃ v,0<p v ∧ h v=hh o ∧ x v=xx o) :
    0<mass p (readPrefix h x i) (readPrefix hh xx i o) := by
  obtain ⟨v,P,H,X⟩ := S
  unfold mass fiberMass
  apply sum_pos'
  · intro v _
    exact hp v
  · refine ⟨v,mem_filter.mpr ⟨mem_univ _,?_⟩,P⟩
    simp [readPrefix,H,X]

private theorem fin_telescope (n : ℕ) (f : ℕ→ℝ) :
    ∑ i : Fin n,(f i.val-f (i.val+1))=f 0-f n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ]
    rw [show (∑ i : Fin n,(f (i.val+1)-f (i.val+1+1)))=f 1-f (n+1) from ih (fun j=>f (j+1))]
    ring

theorem literal_cross_path {n : ℕ} (p : R→ℝ) (hp : ∀ v,0≤p v) (h : R→H) (x : R→Fin n→Bool)
    (hh : Ω→H) (xx : Ω→Fin n→Bool) (o : Ω) (S : ∃ v,0<p v ∧ h v=hh o ∧ x v=xx o) :
    (∑ i : Fin n,-log (bern (transProb p h x i (readPrefix hh xx i.val o)) (xx o i))) =
      -log (mass p (readPrefix h x n) (readPrefix hh xx n o)/mass p (readPrefix h x 0) (readPrefix hh xx 0 o)) := by
  let f (i : ℕ) := log (mass p (readPrefix h x i) (readPrefix hh xx i o))
  have P (i : ℕ) := prefix_mass_positive p hp h x hh xx i o S
  calc
    _ = ∑ i : Fin n, (f i.val-f (i.val+1)) := by
      apply sum_congr rfl
      intro i _
      rw [true_path_transition p hp h x hh xx i o (P i.val),log_div (P (i.val+1)).ne' (P i.val).ne']
      dsimp only [f]
      ring
    _ = f 0-f n := fin_telescope n f
    _ = _ := by rw [log_div (P n).ne' (P 0).ne']; dsimp only [f]; ring

def exteriorCross {n : ℕ} (p : Ω→ℝ) (r : R→ℝ) (h : R→H) (x : R→Fin n→Bool)
    (hh : Ω→H) (xx : Ω→Fin n→Bool) : ℝ :=
  ∑ o,p o*(-log (mass r (readPrefix h x n) (readPrefix hh xx n o)/mass r (readPrefix h x 0) (readPrefix hh xx 0 o)))

theorem actual_exterior_pooled_cross_chain {n : ℕ}
    (p : Ω→ℝ) (hp : ∀ o,0≤p o) (r : R→ℝ) (hr : ∀ v,0≤r v)
    (h : R→H) (x : R→Fin n→Bool) (hh : Ω→H) (xx : Ω→Fin n→Bool)
    (obs : Fin n→Ω→C) (toPool : Fin n→C→Prefix H n)
    (pool : ∀ i o,toPool i (obs i o)=readPrefix hh xx i.val o)
    (supported : ∀ o,0<p o→∃ v,0<r v ∧ h v=hh o ∧ x v=xx o) :
    let q := fun i c=>transProb r h x i (toPool i c)
    exteriorCross p r h x hh xx =
      (∑ i,conditionalEntropy univ p (fun o=>xx o i) (obs i))+
      ∑ i,∑ c,mass p (obs i) c*bitKL (forecast p (obs i) (fun o=>xx o i) c) (q i c) := by
  dsimp only
  unfold exteriorCross
  have L (o : Ω) :
      p o*(-log (mass r (readPrefix h x n) (readPrefix hh xx n o)/mass r (readPrefix h x 0) (readPrefix hh xx 0 o))) =
      ∑ i : Fin n,p o*(-log (bern (transProb r h x i (toPool i (obs i o))) (xx o i))) := by
    by_cases Z : p o=0
    · simp [Z]
    · rw [←mul_sum]
      simp_rw [pool]
      rw [literal_cross_path r hr h x hh xx o (supported o (lt_of_le_of_ne (hp o) (Ne.symm Z)))]
  simp_rw [L]
  rw [sum_comm]
  rw [sum_congr rfl (fun i _=>actual_bit_cross_identity p (obs i) (fun o=>xx o i) hp
      (fun c=>transProb r h x i (toPool i c))),sum_add_distrib]

theorem actual_exterior_pooled_KL_nonnegative {n : ℕ}
    (p : Ω→ℝ) (hp : ∀ o,0≤p o) (r : R→ℝ) (hr : ∀ v,0≤r v)
    (h : R→H) (x : R→Fin n→Bool) (hh : Ω→H) (xx : Ω→Fin n→Bool)
    (obs : Fin n→Ω→C) (toPool : Fin n→C→Prefix H n)
    (pool : ∀ i o,toPool i (obs i o)=readPrefix hh xx i.val o)
    (supported : ∀ o,0<p o→∃ v,0<r v ∧ h v=hh o ∧ x v=xx o) :
    0≤∑ i,∑ c,mass p (obs i) c*bitKL (forecast p (obs i) (fun o=>xx o i) c)
      (transProb r h x i (toPool i c)) := by
  classical
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro c _
  rcases eq_or_lt_of_le (mass_nonneg p (obs i) hp c) with Z|M
  · simp [←Z]
  apply mul_nonneg M.le
  apply bitKL_nonneg _ _ (forecast_unit p (obs i) _ hp c)
    (forecast_unit r (readPrefix h x i.val) (fun v=>x v i) hr (toPool i c))
  intro b B
  have P : 0<bitMass p (obs i) (fun o=>xx o i) c b := by
    rw [←mass_times_forecast p (obs i) _ hp c b]
    exact mul_pos M B
  obtain ⟨o,O,OP⟩ : ∃ o∈(univ.filter (fun o=>xx o i=b)).filter (fun o=>obs i o=c),0<p o := by
    by_contra! N
    exact (not_lt_of_ge (sum_nonpos N)) P
  obtain ⟨OB,OC⟩ := mem_filter.mp O
  have Y := (mem_filter.mp OB).2
  have P0 := prefix_mass_positive r hr h x hh xx i.val o (supported o OP)
  have P1 := prefix_mass_positive r hr h x hh xx (i.val+1) o (supported o OP)
  rw [←OC,pool,←Y]
  change 0<bern (transProb r h x i (readPrefix hh xx i.val o)) (xx o i)
  rw [true_path_transition r hr h x hh xx i o P0]
  exact div_pos P1 P0

theorem actual_exterior_pooled_cross_dominates {n : ℕ}
    (p : Ω→ℝ) (hp : ∀ o,0≤p o) (r : R→ℝ) (hr : ∀ v,0≤r v)
    (h : R→H) (x : R→Fin n→Bool) (hh : Ω→H) (xx : Ω→Fin n→Bool)
    (obs : Fin n→Ω→C) (toPool : Fin n→C→Prefix H n)
    (pool : ∀ i o,toPool i (obs i o)=readPrefix hh xx i.val o)
    (supported : ∀ o,0<p o→∃ v,0<r v ∧ h v=hh o ∧ x v=xx o) :
    (∑ i,conditionalEntropy univ p (fun o=>xx o i) (obs i))≤exteriorCross p r h x hh xx := by
  rw [actual_exterior_pooled_cross_chain p hp r hr h x hh xx obs toPool pool supported]
  exact le_add_of_nonneg_right (actual_exterior_pooled_KL_nonnegative p hp r hr h x hh xx obs toPool pool supported)

end
end FranklV22YZExteriorActualCross
#print axioms FranklV22YZExteriorActualCross.actual_exterior_pooled_cross_chain
#print axioms FranklV22YZExteriorActualCross.actual_exterior_pooled_cross_dominates
