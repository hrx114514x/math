import Suite.PPTV24ProbeTensorChannel
import Suite.PPTV15ChoiAssociative
import Suite.PPTV23ClockMaps
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B C : Type}
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype C] [DecidableEq C] [Nonempty C]
local notation "J" => PPTChoi.choi

theorem trialPower_entryContract (X : Matrix (A×B) (A×B) ℂ)
    (Y : Matrix (B×C) (B×C) ℂ) (n : ℕ) :
    trialPower (entryContract X Y) n=entryContract (trialPower X n) (trialPower Y n) := by
  induction n with
  | zero =>
    have hB : Fintype.card (trialTower B 0)=1 := rfl
    ext i j
    simp [trialPower,entryContract,hB]
  | succ n ih =>
    ext i j
    rw [show trialPower (entryContract X Y) (n+1) i j =
      entryContract X Y (i.1.1,i.2.1) (j.1.1,j.2.1)*
      trialPower (entryContract X Y) n (i.1.2,i.2.2) (j.1.2,j.2.2) from rfl,ih]
    simp only [entryContract,Matrix.of_apply,trialPower,Finset.sum_mul,Finset.mul_sum]
    change _ = ∑ x : B×trialTower B n, ∑ y : B×trialTower B n,
      (X (i.1.1,x.1) (j.1.1,y.1)*trialPower X n (i.1.2,x.2) (j.1.2,y.2))*
      (Y (x.1,i.2.1) (y.1,j.2.1)*trialPower Y n (x.2,i.2.2) (y.2,j.2.2))
    simp only [Fintype.sum_prod_type]
    let f (b b' : B) (s s' : trialTower B n) :=
      (X (i.1.1,b) (j.1.1,b')*trialPower X n (i.1.2,s) (j.1.2,s'))*
      (Y (b,i.2.1) (b',j.2.1)*trialPower Y n (s,i.2.2) (s',j.2.2))
    calc
      _ = ∑ s,∑ s',∑ b,∑ b',f b b' s s' := by
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro s' _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro b' _
        dsimp [f]
        ring
      _ = ∑ s,∑ b,∑ s',∑ b',f b b' s s' := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ b,∑ s,∑ s',∑ b',f b b' s s' := Finset.sum_comm
      _ = ∑ b,∑ s,∑ b',∑ s',f b b' s s' :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))

theorem probeTensorChannel_comp
    (G : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) (H : Matrix B B ℂ→ₗ[ℂ]Matrix C C ℂ) (n : ℕ) :
    probeTensorChannel (H.comp G) n=(probeTensorChannel H n).comp (probeTensorChannel G n) := by
  apply choi_injective_actual
  rw [entryContract_from_Choi]
  simp only [probeTensorChannel,choi_mapFromChoi,entryContract_from_Choi]
  exact trialPower_entryContract _ _ _

theorem probeTensorChannel_id (n : ℕ) :
    probeTensorChannel (LinearMap.id : Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ) n=LinearMap.id := by
  apply choi_injective_actual
  simp only [probeTensorChannel,choi_mapFromChoi]
  induction n with
  | zero =>
    ext i j
    have a : i.1=i.2 := Subsingleton.elim (α:=Unit) _ _
    have b : j.1=j.2 := Subsingleton.elim (α:=Unit) _ _
    simp [trialPower,PPTChoi.choi,Matrix.stdBasisMatrix,a,b,Ne.symm]
  | succ n ih =>
    ext i j
    rw [show trialPower (J (LinearMap.id : Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ)) (n+1) i j =
      J (LinearMap.id : Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ) (i.1.1,i.2.1) (j.1.1,j.2.1)*
      trialPower (J (LinearMap.id : Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ)) n
        (i.1.2,i.2.2) (j.1.2,j.2.2) from rfl,ih]
    rcases i with ⟨⟨a,u⟩,⟨b,v⟩⟩
    rcases j with ⟨⟨a',u'⟩,⟨b',v'⟩⟩
    simp only [PPTChoi.choi,LinearMap.id_coe,id_eq,Matrix.of_apply,Matrix.stdBasisMatrix,Prod.ext_iff]
    change (if a=b ∧ a'=b' then (1:ℂ) else 0)*(if u=v ∧ u'=v' then 1 else 0) =
      if ((a,u):A×trialTower A n)=(b,v) ∧ ((a',u'):A×trialTower A n)=(b',v') then 1 else 0
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all

theorem probeTensorChannel_mapPower
    (G : Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ) (n k : ℕ) :
    probeTensorChannel (mapPower0 G k) n=mapPower0 (probeTensorChannel G n) k := by
  induction k with
  | zero => exact probeTensorChannel_id n
  | succ k ih =>
    rw [mapPower0,probeTensorChannel_comp,ih,mapPower0]

#print axioms probeTensorChannel_mapPower
end
end LeanSuite.PPTSlot
