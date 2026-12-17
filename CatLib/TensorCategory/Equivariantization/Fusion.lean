/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:14:28 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Finiteness
public import CatLib.TensorCategory.Equivariantization.Rigid
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing

/-! # Maschke's theorem for equivariantization

For an equivariant object `Y`, the map `Y ⟶ Ind(U Y) ⟶ Y` from the two
adjunctions is `|G| • 𝟙 Y`. Hence `Y` is a retract of the induced object
when `|G|` is invertible. This proves semisimplicity in the abelian setting,
before using the monoidal structure to obtain a fusion category.

See EGNO, *Tensor Categories*, §4.15.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory Limits MonoidalCategory CategoricalGroupAction

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

section Maschke
variable (k : Type*) [Field k] {G C : Type*} [Group G] [Fintype G] [Category* C]
  [CategoricalGroupAction G C] [Abelian C] [Linear k C] [∀ g : G, (act C g).Linear k]

/-- The composite of the coinduction unit and induction counit is multiplication by `|G|`. -/
theorem inductionLift_desc_id (Y : EquivariantObject G C) :
    inductionLift (Y := Y) (𝟙 Y.obj) ≫ inductionDesc (Y := Y) (𝟙 Y.obj) =
      (Fintype.card G : k) • 𝟙 Y := by
  apply Hom.ext
  rw [comp_hom, smul_hom, id_hom]
  dsimp only [inductionLift, inductionDesc]
  rw [biproduct.lift_desc]
  trans ∑ _g : G, 𝟙 Y.obj
  · apply Finset.sum_congr rfl
    intro g _
    rw [(act C g).map_id, Category.comp_id, Category.id_comp, Iso.inv_hom_id]
  · rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

variable [NeZero (Fintype.card G : k)]

/-- Dividing the adjunction unit by `|G|` exhibits `Y` as a retract of `Ind (U Y)`. -/
def inductionRetract (Y : EquivariantObject G C) : Retract Y ((induction G C).obj Y.obj) where
  i := (Fintype.card G : k)⁻¹ • inductionLift (𝟙 Y.obj)
  r := inductionDesc (𝟙 Y.obj)
  retract := by
    rw [Linear.smul_comp, inductionLift_desc_id k, inv_smul_smul₀ (NeZero.ne _)]

include k in
/-- Projectivity of the underlying object lifts when `|G|` is invertible in `k`. -/
theorem projective_of_forget (Y : EquivariantObject G C) (p : Projective Y.obj) :
    Projective Y := by
  let := (inductionAdjunction G C).map_projective Y.obj p
  exact (inductionRetract k Y).projective

include k in
/-- Maschke's theorem for a linear action on a finite semisimple abelian category. -/
theorem semisimple [FiniteAbelianCategory k C] (ss : ∀ X : C, IsFiniteSemisimple X)
    (Y : EquivariantObject G C) : IsFiniteSemisimple Y := by
  apply semisimple_of_split_sequences _ (LocallyFinite.finite_length (k := k) Y)
  intro S hs _
  let := projective_of_forget k S.X₃ (projective_of_semisimple ss _)
  exact ⟨hs.splittingOfProjective⟩

end Maschke

variable (k G C : Type*) [Field k] [Group G] [Category* C]
  [CategoricalGroupAction G C]

/-- Equivariantization of a finite tensor category is finite tensor.
No restriction on the characteristic is needed here. -/
@[instance_reducible] def finiteTensor [Finite G] [FiniteTensorCategory k C]
    [TensorGroupAction k G C] : FiniteTensorCategory k (EquivariantObject G C) := by
  let : IsMultitensorCategory k (EquivariantObject G C) := {}
  let : IsTensorCategory k (EquivariantObject G C) := {
    unit_scalars := scalarEnd k (𝟙_ (EquivariantObject G C))
      (IsTensorCategory.unit_scalars (k := k) (C := C)) }
  exact FiniteTensorCategory.ofExisting k _

variable [Fintype G] [FusionCategory k C] [TensorGroupAction k G C]
  [NeZero (Fintype.card G : k)]

/-- For a finite group acting by tensor autoequivalences and `|G| ≠ 0` in `k`,
the induced abelian, linear, monoidal and rigid structures make `Cᴳ` fusion. -/
theorem isFusion : IsFusionCategory k (EquivariantObject G C) := by
  let : IsMultitensorCategory k (EquivariantObject G C) := {}
  let := FiniteAbelianCategory.finite_simples (k := k) (C := EquivariantObject G C)
  exact IsFusionCategory.ofSemisimple k _
    (semisimple k (IsMultifusionCategory.semisimple (k := k) (C := C)))
    (scalarEnd k (𝟙_ (EquivariantObject G C)) (IsTensorCategory.unit_scalars (k := k) (C := C)))

/-- The canonical fusion structure on `Cᴳ`, using the original tensor product and lifted duals. -/
instance fusion : FusionCategory k (EquivariantObject G C) := by
  let := isFusion k G C
  exact FusionCategory.ofExisting k _

end CatLib.EquivariantObject
