/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:32:01 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Twist
public import CatLib.TensorCategory.Equivariantization.Fusion
public import CatLib.TensorCategory.Module.FiniteModules

/-! # The Galois map for an algebra action

For an action of `G` on an algebra object `A`, the canonical map sends
`a ⊗ b` to the family `(a ρ(g)(b))_g`. Its invertibility is the internal
Galois condition. Here we identify its restrictions along the two
coface maps obtained by inserting the unit of `A`.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C G : Type*} [Category* C] [MonoidalCategory C] [Group G] [Finite G]
  [Abelian C] (A : Mon C) (ρ : G →* End A)

/-- The categorical Galois map `A ⊗ A ⟶ ⨁ g : G, A` with component `a ⊗ b ↦ a ρ(g)(b)`. -/
def canonicalMap : A.X ⊗ A.X ⟶ ⨁ fun _ : G => A.X :=
  biproduct.lift (fun g => A.X ◁ actHom A ρ g ≫ μ[A.X])

@[reassoc (attr := simp)] theorem canonicalMap_π (g : G) :
    canonicalMap A ρ ≫ biproduct.π _ g = A.X ◁ actHom A ρ g ≫ μ[A.X] :=
  biproduct.lift_π _ _

/-- The component at `g` sends `1 ⊗ b` to `ρ(g)(b)`. -/
theorem canonicalMap_left (g : G) :
    (λ_ A.X).inv ≫ η[A.X] ▷ A.X ≫ canonicalMap A ρ ≫ biproduct.π _ g = actHom A ρ g := by
  rw [canonicalMap_π, ← whisker_exchange_assoc, MonObj.one_mul,
    leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The component at `g` sends `b ⊗ 1` to `b`. -/
theorem canonicalMap_right (g : G) :
    (ρ_ A.X).inv ≫ A.X ◁ η[A.X] ≫ canonicalMap A ρ ≫ biproduct.π _ g = 𝟙 A.X := by
  rw [canonicalMap_π, ← whiskerLeft_comp_assoc, IsMonHom.one_hom, MonObj.mul_one,
    Iso.inv_hom_id]

end CatLib.GaloisAlgebra
