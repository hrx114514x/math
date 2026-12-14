import Suite.PartiteActualTrialAverages

namespace FKS
open LeanSuite.PartiteVectorMoment (unretained_choice_count)
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {edges : E→Finset V} {h : E→ℝ} {s : Finset E}

def partiteRawClientCost {a : BlockerAssignment edges h s} (pal : PartiteTiePalette a)
    (trial : PartiteTrial a) (e : E) : ℝ :=
  open Classical in if partiteRetained pal trial e then 0
    else 1/3+partiteDiscount (edges e).card

def partiteExpectedClientCost {a : BlockerAssignment edges h s} (pal : PartiteTiePalette a)
    (e : E) : ℝ :=
  (∑ trial : PartiteTrial a,partiteRawClientCost pal trial e) / Fintype.card (PartiteTrial a)

theorem partite_actual_expected_tie_exact {a : BlockerAssignment edges h s}
    (pal : PartiteTiePalette a) (he : ∀ e,(edges e).Nonempty) (e : E)
    (ht : 2*loss edges s h e=h (a.pivot e)) :
    partiteExpectedClientCost pal e=
      (1/3+partiteDiscount (edges e).card)*((partitePaletteSize a (a.pivot e)-1:ℕ):ℝ)/
        (partitePaletteSize a (a.pivot e):ℝ) := by
  classical
  let f := a.pivot e
  let n := partitePaletteSize a f
  let G := (1/3+partiteDiscount (edges e).card : ℝ)
  have H : e∈a.tieClients f := (a.mem_tieClients e f).2 ⟨rfl,ht⟩
  let c : Fin n := pal.color f ⟨e,H⟩
  have raw (u : PartiteTrial a) : partiteRawClientCost pal u e=
      if u f=c then 0 else G := by
    unfold partiteRawClientCost
    by_cases a' : u f=c
    · have hr : partiteRetained pal u e := ⟨rfl,Or.inr ⟨H,a'.symm⟩⟩
      rw [if_pos hr,if_pos a']
    · have hr : ¬partiteRetained pal u e := by
        intro r
        rcases r.2 with x|⟨k,j⟩
        · exact not_lt_of_ge ht.ge x
        · exact a' j.symm
      rw [if_neg hr,if_neg a']
  have c0 (f' : E) : (Finset.univ : Finset (Fin (partitePaletteSize a f'))).Nonempty :=
    ⟨⟨0,partite_palette_size_pos a he f'⟩,Finset.mem_univ _⟩
  have Q := partite_uniform_dependent_pi_mean_eval
    (fun f' : E=>(Finset.univ : Finset (Fin (partitePaletteSize a f')))) c0 f
      (fun b=>if b=c then 0 else G)
  simp only [Fintype.piFinset_univ,Finset.card_univ,Fintype.card_fin] at Q
  unfold partiteExpectedClientCost
  simp_rw [raw]
  change (∑ u : (∀ f',Fin (partitePaletteSize a f')),if u f=c then 0 else G)/
    (Fintype.card (∀ f',Fin (partitePaletteSize a f')):ℝ)=G*((n-1:ℕ):ℝ)/(n:ℝ)
  rw [Q]
  have eq : (∑ b : Fin n,if b=c then 0 else G)=
      ∑ _b∈Finset.univ.filter (fun b : Fin n=>b≠c),G := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : b=c <;> simp [h]
  rw [eq,Finset.sum_const,nsmul_eq_mul,unretained_choice_count c,mul_comm ((n-1:ℕ):ℝ) G]

theorem partite_actual_strict_cost_zero {a : BlockerAssignment edges h s}
    (pal : PartiteTiePalette a) (e : E) (H : 2*loss edges s h e<h (a.pivot e)) :
    partiteExpectedClientCost pal e=0 := by
  have r (u : PartiteTrial a) : partiteRetained pal u e := ⟨rfl,Or.inl H⟩
  simp [partiteExpectedClientCost,partiteRawClientCost,r]

theorem partite_actual_all_costs_le_two_thirds {a : BlockerAssignment edges h s}
    (pal : PartiteTiePalette a) (rank : ∀ e,4≤(edges e).card) (e : E) :
    partiteExpectedClientCost pal e≤2/3 := by
  letI : Nonempty (PartiteTrial a) := partite_trial_nonempty a
    (fun e=>Finset.card_pos.mp (by have H:=rank e; omega))
  have P : 0<(Fintype.card (PartiteTrial a):ℝ) := by exact_mod_cast Fintype.card_pos
  unfold partiteExpectedClientCost
  apply (div_le_iff₀ P).mpr
  have g : partiteDiscount (edges e).card≤1/3 := by
    have K : (4:ℝ)≤(edges e).card := by exact_mod_cast rank e
    exact one_div_le_one_div_of_le (by norm_num) (show (3:ℝ)≤(edges e).card-1 by linarith)
  have Q (u : PartiteTrial a) : partiteRawClientCost pal u e≤2/3 := by
    unfold partiteRawClientCost
    split <;> linarith only [g]
  calc
    _≤∑ _u : PartiteTrial a,(2/3:ℝ) := Finset.sum_le_sum (fun u _=>Q u)
    _=_ := by simp [mul_comm]

#print axioms partite_actual_expected_tie_exact
#print axioms partite_actual_all_costs_le_two_thirds
end
end FKS
