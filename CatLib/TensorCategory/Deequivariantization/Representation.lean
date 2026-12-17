/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:38:22 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Descent
public import CatLib.TensorCategory.Deequivariantization.GaloisFunctor
public import CatLib.Models.FiniteGroupRepresentations.RegularAlgebra
public import CatLib.FusionCategory.Center.Linear

/-! # De-equivariantization via the function algebra of a finite group

An additive tensor functor `F : Repₖ(G) ⥤ C` gives the algebra `A = F(kᴳ)`.
Right translations act on `C_A` by twisting scalars. The free-module
comparison realizes `C ≃ (C_A)ᴳ` when `|G|` is invertible in `k`.
In particular this applies to a central copy of `Repₖ(G)` via the composite
`Repₖ(G) ⥤ Z(C) ⥤ C`.

See EGNO, *Tensor Categories*, §§4.15 and 8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory MonObj GaloisAlgebra FiniteGroupRepresentations
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {C : Type*} [Category* C]
  [MonoidalCategory C] (F : FDRep k G ⥤ C) [F.Monoidal]

/-- The function algebra `A = F(kᴳ)` with its transported pointwise multiplication. -/
abbrev algebra : Mon C := F.mapMon.obj (functionAlgebra k G)

/-- The de-equivariantized category is the category of right modules over `F(kᴳ)`. -/
abbrev Modules := RightModules (algebra F).X

/-- Right translations of the function algebra twist the module structures. -/
@[instance_reducible] def action : CategoricalGroupAction G (Modules F) :=
  GaloisAlgebra.action (algebra F) (mapAction F _ (rightTranslation k G))

/-- Equivariant objects for the actual action by twists on `C_A`. -/
abbrev Equivariant := letI := action F; EquivariantObject G (Modules F)

variable [Abelian C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C]
  [MonoidalLinear k C] [NeZero (Fintype.card G : k)] [F.Additive]

/-- De-equivariantization followed by equivariantization recovers the original
category by `X ↦ (X ⊗ F(kᴳ), 1 ⊗ F(R_g))`. -/
def recovery : C ≌ Equivariant F := by
  letI : NeZero (Nat.card G : k) := by rw [Nat.card_eq_fintype_card]; infer_instance
  letI : IsIso (canonicalMap (functionAlgebra k G) (rightTranslation k G)) :=
    functionAlgebra_galois k G
  letI := isIso_canonicalMap_map F (functionAlgebra k G) (rightTranslation k G)
  letI := isSplitMono_map_one F (functionAlgebra k G)
  exact descent k (algebra F) (mapAction F _ (rightTranslation k G))
    ((functionAlgebra_separable k G).map F _)

@[simp] theorem recovery_obj (X : C) :
    letI := action F
    ((recovery F).functor.obj X).obj.A = X ⊗ (algebra F).X := rfl

theorem recovery_map {X Y : C} (f : X ⟶ Y) :
    letI := action F
    ((recovery F).functor.map f).hom.f = f ▷ (algebra F).X := rfl

/-- Applied to a central tensor functor `J : Repₖ(G) ⥤ Z(C)`, descent recovers
`C` from the equivariant modules over the underlying algebra of `J(kᴳ)`. -/
def centralRecovery (J : FDRep k G ⥤ Center C) [J.Monoidal] [J.Additive] :
    C ≌ Equivariant (J ⋙ Center.forget C) :=
  recovery (J ⋙ Center.forget C)

end CatLib.Deequivariantization
