import Suite.FranklV22YZLateB18CountInterface

namespace FranklV22YZB18EntropyTowers
open Real Finset Set
open FranklV10MaskedConstants (bitEntropy)
open FranklV10Coupling (entropyTerm)
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZLateB18CountInterface (avg avg_mul avg_sub)

theorem avg_add {I : Type*} [Fintype I] (a f g : I→ℝ) :
    avg a (fun i=>f i+g i)=avg a f+avg a g := by
  simp [avg,mul_add,Finset.sum_add_distrib]

theorem avg_const {I : Type*} [Fintype I] (a : I→ℝ) (c : ℝ) :
    avg a (fun _=>c)=(∑ i,a i)*c := by rw [avg,←Finset.sum_mul]

/-- Bernoulli information tower, with total weight explicit (this also covers
the count-positive branch whose measure is less than one). -/
theorem actual_Bernoulli_entropy_tower {I : Type*} [Fintype I] (a p : I→ℝ) (b : ℝ)
    (H : avg a p=(∑ i,a i)*b) :
    avg a (fun i=>KL (p i) b)=(∑ i,a i)*bitEntropy b-avg a (fun i=>bitEntropy (p i)) := by
  have E (i : I) : KL (p i) b = -bitEntropy (p i)-
      (log b*p i+log (1-b)*(1-p i)) := by
    unfold KL bitEntropy entropyTerm
    ring
  simp_rw [E]
  rw [avg_sub,avg_add,avg_mul,avg_mul,avg_sub,avg_const,H,
    show (fun i=>-bitEntropy (p i))=(fun i=>(-1:ℝ)*bitEntropy (p i)) by funext i; ring,
    avg_mul]
  unfold bitEntropy entropyTerm
  ring

theorem bitEntropy_complement (x : ℝ) : bitEntropy (1-x)=bitEntropy x := by
  unfold bitEntropy
  rw [show 1-(1-x)=x by ring,add_comm]

/-- The original unconditional two-arm count law's conditional binary entropy;
it is the ternary count entropy less the entropy of count zero. -/
theorem original_unconditional_count_entropy (m : ℝ) (P : m∈Ioo (0:ℝ) 1) :
    (1-m*m)*bitEntropy ((1-m)/(1+m)) =
      2*bitEntropy m-2*m*(1-m)*log 2-bitEntropy (m*m) := by
  have Z : 1+m ≠ 0 := by linarith [P.1]
  have N : 1-m ≠ 0 := (sub_pos.mpr P.2).ne'
  have M : m≠0 := P.1.ne'
  have U : 1-(1-m)/(1+m)=2*m/(1+m) := by field_simp [Z] <;> ring
  have V : 1-m*m=(1-m)*(1+m) := by ring
  unfold bitEntropy entropyTerm
  rw [U,V,log_div N Z,log_div (mul_ne_zero (by norm_num) M) Z,
    log_mul (by norm_num : (2:ℝ)≠0) M,log_mul M M,log_mul N Z]
  field_simp [Z]
  ring

/-- Literal entropy conversion of the count-positive KL and the two
pooled singleton KLs. p is count-zero and t is count-one at each receipt. -/
theorem original_count_and_pool_entropy_accounts {J : Type*} [Fintype J]
    (c p t : J→ℝ) (m : ℝ) (PM : m∈Ioo (0:ℝ) 1)
    (N : ∑ j,c j=1) (P : ∀ j,p j≤1) (T : ∀ j,0≤t j ∧ t j≤1-p j)
    (PMean : avg c p=m*m) (TMean : avg c t=2*m*(1-m)) :
    let ρ := (1-m)/(1+m)
    let α := avg c (fun j=>(1-p j)*KL ((1-p j-t j)/(1-p j)) ρ)
    let D := fun r=>avg c (fun j=>KL (p j+r*t j) (m*m+2*r*m*(1-m)))
    α = 2*bitEntropy m-2*m*(1-m)*log 2-bitEntropy (m*m)-
      avg c (fun j=>(1-p j)*bitEntropy (t j/(1-p j))) ∧
    ∀ r,D r=bitEntropy (m*m+2*r*m*(1-m))-avg c (fun j=>bitEntropy (p j+r*t j)) := by
  dsimp only
  let ρ := (1-m)/(1+m)
  let d := fun j=>1-p j
  let v := fun j=>(d j-t j)/d j
  let w := fun j=>c j*d j
  have DM : avg c d=1-m*m := by
    change avg c (fun j=>1-p j)=1-m*m
    rw [avg_sub,avg_const,N,one_mul,PMean]
  have WM : ∑ j,w j=1-m*m := DM
  have Wprod (j : J) : d j*v j=d j-t j := by
    by_cases J0 : d j=0
    · have t0 : t j=0 := le_antisymm ((T j).2.trans_eq J0) (T j).1
      simp [J0,t0]
    · dsimp [v]
      field_simp [J0]
  have WV : avg w v=(∑ j,w j)*ρ := by
    have E : avg w v=avg c (fun j=>d j-t j) := by
      apply Finset.sum_congr rfl
      intro j _
      change c j*d j*v j=c j*(d j-t j)
      rw [mul_assoc,Wprod]
    rw [E,avg_sub,DM,TMean,WM]
    dsimp [ρ]
    field_simp [show 1+m≠0 by linarith [PM.1]]
    ring
  have A1 := actual_Bernoulli_entropy_tower w v ρ WV
  have A2 : avg w (fun j=>bitEntropy (v j)) =
      avg c (fun j=>d j*bitEntropy (t j/d j)) := by
    apply Finset.sum_congr rfl
    intro j _
    change c j*d j*bitEntropy (v j)=c j*(d j*bitEntropy (t j/d j))
    rw [mul_assoc]
    by_cases J0 : d j=0
    · simp [J0]
    · have H : v j=1-t j/d j := by dsimp [v]; field_simp [J0]
      rw [H,bitEntropy_complement]
  have A3 : avg w (fun j=>KL (v j) ρ) =
      avg c (fun j=>d j*KL (v j) ρ) := by
    apply Finset.sum_congr rfl
    intro j _
    change c j*d j*KL (v j) ρ=c j*(d j*KL (v j) ρ)
    ring
  rw [WM,original_unconditional_count_entropy m PM,A2,A3] at A1
  refine ⟨A1,?_⟩
  intro r
  have R : avg c (fun j=>p j+r*t j)=(∑ j,c j)*(m*m+2*r*m*(1-m)) := by
    rw [avg_add,avg_mul,PMean,TMean,N,one_mul]
    ring
  simpa only [N,one_mul] using actual_Bernoulli_entropy_tower c
    (fun j=>p j+r*t j) (m*m+2*r*m*(1-m)) R

end FranklV22YZB18EntropyTowers
#print axioms FranklV22YZB18EntropyTowers.actual_Bernoulli_entropy_tower
#print axioms FranklV22YZB18EntropyTowers.original_unconditional_count_entropy
#print axioms FranklV22YZB18EntropyTowers.original_count_and_pool_entropy_accounts

