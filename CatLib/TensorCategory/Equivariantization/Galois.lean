/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:48:19 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Fusion
public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Scalar conjugation commutes with equivariantization -/

@[expose] public section
namespace CatLib
open CategoryTheory CategoricalGroupAction TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k G C : Type*} [Field k] [Group G] [Category* C] [FusionCategory k C]
    [CategoricalGroupAction G C] [A : TensorGroupAction k G C] (σ : k ≃+* k)

/-- Restrict both scalar actions in every action functor. -/
@[instance_reducible] def TensorGroupAction.conjugate :
    letI := FusionCategory.conjugate (C := C) σ
    TensorGroupAction k G C :=
  let m := A.toMonoidalGroupAction
  let l (g : G) := conjugate_linear σ (act C g)
  letI := FusionCategory.conjugate (C := C) σ
  { m with linear := l }


/-- The identity on equivariant objects intertwines the two linear structures
obtained by conjugating before or after equivariantization. -/
theorem EquivariantObject.conjugate_equivalent [Fintype G] [NeZero (Fintype.card G : k)] :
    let L := conjugateLinear (C := EquivariantObject G C) σ
    let t := TensorGroupAction.conjugate (C := C) (G := G) σ
    letI := FusionCategory.conjugate (C := C) σ
    letI := t
    @IsTensorEquivalent k _ (EquivariantObject G C) _ _ L _ (EquivariantObject G C) _ _ _ _ := by
  let L := conjugateLinear (C := EquivariantObject G C) σ
  let t := TensorGroupAction.conjugate (C := C) (G := G) σ
  let := FusionCategory.conjugate (C := C) σ
  let := t
  refine (@isTensorEquivalent_iff k _ (EquivariantObject G C) _ _ L _ (EquivariantObject G C) _ _ _ _).2
    ⟨CategoryTheory.Equivalence.refl, inferInstanceAs (𝟭 (EquivariantObject G C)).Monoidal,
      inferInstanceAs (𝟭 (EquivariantObject G C)).Additive,?_⟩
  exact ⟨fun f r => EquivariantObject.Hom.ext rfl⟩

end CatLib
