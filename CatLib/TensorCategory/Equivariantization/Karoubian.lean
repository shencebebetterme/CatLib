/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:21:08 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Abelian
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Karoubian equivariantization

Idempotents split equivariantly by creation of the equalizer of the
idempotent and the identity. No inversion of the group order is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory Limits Idempotents CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
variable (G : Type*) [Group G] (C : Type*) [Category* C] [CategoricalGroupAction G C]

/-- Equivariant objects in an idempotent complete category are idempotent complete. -/
theorem idempotentComplete [IsIdempotentComplete C] :
    IsIdempotentComplete (EquivariantObject G C) := by
  apply (isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).mpr
  intro X p hp
  have e : p.hom ≫ p.hom = p.hom := congrArg Hom.hom hp
  have : HasEqualizer (𝟙 X.obj) p.hom :=
    (isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).mp inferInstance _ _ e
  let D := parallelPair (𝟙 X) p
  have : HasLimit (D ⋙ forget G C) :=
    hasLimit_of_iso (F := parallelPair (𝟙 X.obj) p.hom) (diagramIsoParallelPair (D ⋙ forget G C)).symm
  exact hasLimit_of_created D (forget G C)

variable [Preadditive C]

/-- Finite biproducts are created on the underlying objects. -/
theorem finiteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts (EquivariantObject G C) := by
  let : HasFiniteProducts (EquivariantObject G C) := ⟨fun _ => inferInstance⟩
  exact HasFiniteBiproducts.of_hasFiniteProducts

variable (k : Type*) [Field k] [HasBinaryProducts C] [Linear k C]
    [∀ g : G, (act C g).Linear k]

/-- The intertwiner spaces are finite-dimensional when the carrier Hom spaces are. -/
theorem hom_finite [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] (X Y : EquivariantObject G C) :
    FiniteDimensional k (X ⟶ Y) :=
  FiniteDimensional.of_injective ((forget G C).mapLinearMap k) (forget G C).map_injective

end CatLib.EquivariantObject
