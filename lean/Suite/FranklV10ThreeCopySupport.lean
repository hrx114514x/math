import Suite.FranklV10ShiftCrossEntropy

namespace FranklV10ThreeCopySupport
open Finset Real FranklV10Coupling FranklV10ShiftCrossEntropy
noncomputable section
variable {A : Type*} [DecidableEq A]

/-- Exact finite support-entropy inequality, with the actual uniform
reference law on the specified support. -/
theorem entropy_le_log_card (S : Finset A) (p : A→ℝ)
    (hp : ∀ a∈S,0≤p a) (hP : ∑ a∈S,p a=1) :
    (∑ a∈S,entropyTerm (p a))≤log (S.card:ℝ) := by
  have hS : S.Nonempty := by
    by_contra hn
    have he : S=∅ := not_nonempty_iff_eq_empty.mp hn
    simp [he] at hP
  have hcard : 0<(S.card:ℝ) := by exact_mod_cast card_pos.mpr hS
  let q : A→ℝ := fun _ => 1/(S.card:ℝ)
  have hq : ∀ a,0<q a := fun _ => div_pos zero_lt_one hcard
  have hQ : ∑ a∈S,q a=1 := by
    simp [q,nsmul_eq_mul,hcard.ne']
  have hh := finite_cross_entropy_dominates S p q hp (fun a _ => (hq a).le) hP hQ (fun a _ _ => hq a)
  have he (a : A) : -(p a*log (q a))=p a*log (S.card:ℝ) := by
    unfold q
    rw [log_div one_ne_zero hcard.ne',log_one,zero_sub,mul_neg,neg_neg]
  simp_rw [he,←sum_mul,hP,one_mul] at hh
  exact hh

def twoCopyImage (A₀ : Finset A) (join : A→A→A) :=
  (A₀×ˢA₀).image (fun xy => join xy.1 xy.2)

def threeCopyImage (A₀ : Finset A) (join : A→A→A) :=
  ((A₀×ˢA₀)×ˢA₀).image (fun xyz => join (join xyz.1.1 xyz.1.2) xyz.2)

theorem two_image_in_three (A₀ : Finset A) (join : A→A→A)
    (hidem : ∀ x,join x x=x) (hassoc : ∀ x y z,join (join x y) z=join x (join y z)) :
    twoCopyImage A₀ join⊆threeCopyImage A₀ join := by
  intro a ha
  obtain ⟨xy,hxy,rfl⟩ := mem_image.mp ha
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  exact mem_image.mpr ⟨(xy,xy.2),mem_product.mpr ⟨hxy,hy⟩,by simp [hassoc,hidem]⟩

/-- The exact finite three-copy image-size conclusion from the
conditional entropy gain premise. No assertion of that gain is made. -/
theorem three_copy_support_count (A₀ : Finset A) (join : A→A→A) (p : A→ℝ) (g : ℝ)
    (hA : A₀.Nonempty)
    (hp : ∀ a∈threeCopyImage A₀ join,0≤p a)
    (hP : ∑ a∈threeCopyImage A₀ join,p a=1)
    (hentropy : (1+g)*log (A₀.card:ℝ)≤∑ a∈threeCopyImage A₀ join,entropyTerm (p a)) :
    (A₀.card:ℝ)^(1+g)≤((threeCopyImage A₀ join).card:ℝ) := by
  have hcard : 0<(A₀.card:ℝ) := by exact_mod_cast card_pos.mpr hA
  obtain ⟨a,ha⟩ := hA
  have hS : (threeCopyImage A₀ join).Nonempty :=
    ⟨join (join a a) a,mem_image.mpr ⟨((a,a),a),by simp [ha],rfl⟩⟩
  have hk : 0<((threeCopyImage A₀ join).card:ℝ) := by exact_mod_cast card_pos.mpr hS
  have h := hentropy.trans (entropy_le_log_card (threeCopyImage A₀ join) p hp hP)
  have hh := exp_le_exp.mpr h
  rw [exp_log hk,mul_comm (1+g),← rpow_def_of_pos hcard] at hh
  exact hh

end
end FranklV10ThreeCopySupport
#print axioms FranklV10ThreeCopySupport.two_image_in_three
#print axioms FranklV10ThreeCopySupport.three_copy_support_count
