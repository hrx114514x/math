import Suite.RankGram

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1200000

private theorem inner_split_product_row {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (u X Y : G) (hu : ⟪u,u⟫_ℂ = 1) (x y : ℂ)
    (hx : ⟪u,X⟫_ℂ = x) (hy : ⟪u,Y⟫_ℂ = y) :
    ⟪X-x • u, Y-y • u⟫_ℂ = ⟪X,Y⟫_ℂ - star x*y := by
  have h1 : ⟪X,u⟫_ℂ = star x := by rw [← inner_conj_symm, hx]; rfl
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hx, hy, h1, hu,
    mul_one, starRingEnd_apply]
  ring

/-- An actual pair of matched product rows can be deleted together:
the remaining Gram systems still satisfy the original crossed identity.
This is the algebraic projector subtraction in rank-bound §3. -/
theorem matched_product_row_split
    {A B F F' : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    {C : A → B → F} {Cp : A → B → F'}
    (gram : CrossGram C Cp) (v : F) (vp : F')
    (hu : ⟪v,v⟫_ℂ = 1) (hup : ⟪vp,vp⟫_ℂ = 1) (a : A → ℂ) (b : B → ℂ)
    (orig : ∀ x y, ⟪v,C x y⟫_ℂ = a x * b y)
    (prime : ∀ x y, ⟪vp,Cp x y⟫_ℂ = star (a x) * b y) :
    CrossGram (fun x y => C x y - (a x * b y) • v)
      (fun x y => Cp x y - (star (a x) * b y) • vp) := by
  intro x z y w
  dsimp only
  rw [inner_split_product_row vp _ _ hup _ _ (prime x y) (prime z w),
    inner_split_product_row v _ _ hu _ _ (orig z y) (orig x w),
    gram x z y w, star_mul, star_mul, star_star]
  ring

#print axioms matched_product_row_split
end PPTRank
