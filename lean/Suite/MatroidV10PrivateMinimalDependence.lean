import Suite.FKSSamplingBlockEliminate
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]

/-- A minimal-support nonzero derivative-kernel vector: its active
columns are at most the number of touched rows plus one, and a touched
row never has exactly one nonzero active column. -/
theorem private_minimal_derivative_dependence
    (a : D → R → ℝ)
    (hKer : ∃ f : D → ℝ, f≠0 ∧ ∀ r, (∑ d : D,f d*a d r)=0) :
    ∃ (f : D → ℝ) (T : Finset D) (W : Finset R),
      f≠0 ∧ (∀ d,d∈T ↔ f d≠0) ∧ (∀ r,(∑ d : D,f d*a d r)=0) ∧
      (∀ r,r∈W ↔ ∃ d∈T,a d r≠0) ∧ T.card≤W.card+1 ∧
      ∀ r∈W,2≤(T.filter (fun d => a d r≠0)).card := by
  classical
  let supp (f : D → ℝ) := (Finset.univ : Finset D).filter (fun d => f d≠0)
  let P (n : ℕ) : Prop := ∃ f : D → ℝ, f≠0 ∧ (∀ r,(∑ d : D,f d*a d r)=0) ∧ (supp f).card=n
  have hP : ∃ n,P n := by
    obtain ⟨f,hf,hK⟩ := hKer
    exact ⟨(supp f).card,f,hf,hK,rfl⟩
  obtain ⟨f,hf,hK,hCard⟩ := Nat.find_spec hP
  let T := supp f
  let W := (Finset.univ : Finset R).filter (fun r => ∃ d∈T,a d r≠0)
  have hT (d : D) : d∈T ↔ f d≠0 := by simp [T,supp]
  have hW (r : R) : r∈W ↔ ∃ d∈T,a d r≠0 := by simp [W]
  have hNon : T.Nonempty := by
    apply Classical.byContradiction
    intro hn
    apply hf
    funext d
    have := Finset.not_nonempty_iff_eq_empty.mp hn
    have hd : d∉T := by simp [this]
    by_contra hg
    exact hd ((hT d).mpr hg)
  obtain ⟨d₀,hd₀⟩ := hNon
  let S := T.erase d₀
  have hInd : LinearIndependent ℝ (fun d : S => fun r : W => a d.val r.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg d
    let ext (j : D) := if hj : j∈S then g ⟨j,hj⟩ else 0
    have hOff (j : D) (hj : j∉S) : ext j=0 := by simp only [ext,dif_neg hj]
    have hSupp : supp ext⊆S := by
      intro j hj
      by_contra h
      exact (Finset.mem_filter.mp hj).2 (hOff j h)
    have hExt (r : R) : (∑ j : D,ext j*a j r)=0 := by
      by_cases hr : r∈W
      · have hVal := congrFun hg (⟨r,hr⟩ : W)
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hVal
        have hEq : (∑ j : S,g j*a j.val r)=∑ j ∈ S,ext j*a j r := by
          rw [← Finset.sum_attach S (fun j => ext j*a j r)]
          have hu : S.attach = (Finset.univ : Finset S) := by ext j; simp
          rw [hu]
          apply Finset.sum_congr rfl
          intro j _
          simp only [ext,dif_pos j.property]
        rw [hEq] at hVal
        rw [← hVal]
        symm
        exact Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [hOff j hj])
      · apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j∈S
        · have hz : a j r=0 := by
            apply Classical.byContradiction
            intro hn
            exact hr ((hW r).mpr ⟨j,Finset.mem_of_mem_erase hj,hn⟩)
          simp [hz]
        · simp [hOff j hj]
    have hZero : ext=0 := by
      apply Classical.byContradiction
      intro he
      have hMin := Nat.find_min' hP ⟨ext,he,hExt,rfl⟩
      have hLe := Finset.card_le_card hSupp
      have hS : S.card=T.card-1 := Finset.card_erase_of_mem hd₀
      have hTpos : 0<T.card := Finset.card_pos.mpr ⟨d₀,hd₀⟩
      change T.card=Nat.find hP at hCard
      omega
    have hEval := congrFun hZero d.val
    simpa only [ext,dif_pos d.property,Pi.zero_apply] using hEval
  have hDim := hInd.fintype_card_le_finrank
  have hDim' : S.card≤W.card := by
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using hDim
  have hTc : T.card≤W.card+1 := by
    have hS : S.card=T.card-1 := Finset.card_erase_of_mem hd₀
    omega
  refine ⟨f,T,W,hf,hT,hK,hW,hTc,?_⟩
  intro r hr
  obtain ⟨d,hd,ha⟩ := (hW r).mp hr
  let B := T.filter (fun e => a e r≠0)
  have hdB : d∈B := Finset.mem_filter.mpr ⟨hd,ha⟩
  have hBpos : 0<B.card := Finset.card_pos.mpr ⟨d,hdB⟩
  change 2≤B.card
  apply Classical.byContradiction
  intro hn
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp (show B.card=1 by omega)
  have hEq : d=e := by simpa [he] using hdB
  have hB : B={d} := he.trans (congrArg singleton hEq.symm)
  have hZero (e : D) (he : e∉B) : f e*a e r=0 := by
    by_cases h : e∈T
    · have ha0 : a e r=0 := by
        apply Classical.byContradiction; intro h'; exact he (Finset.mem_filter.mpr ⟨h,h'⟩)
      simp [ha0]
    · have hf0 : f e=0 := by apply Classical.byContradiction; intro hn; exact h ((hT e).mpr hn)
      simp [hf0]
  have hSum : (∑ e ∈ B,f e*a e r)=∑ e : D,f e*a e r :=
    Finset.sum_subset (Finset.subset_univ B) (fun e _ he => hZero e he)
  rw [hB,Finset.sum_singleton,hK] at hSum
  exact (mul_ne_zero ((hT d).mp hd) ha) hSum

#print axioms private_minimal_derivative_dependence
end
end MatroidBounds
