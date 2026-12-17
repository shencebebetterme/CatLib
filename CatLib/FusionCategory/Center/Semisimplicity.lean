/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Finiteness
public import CatLib.FusionCategory.Center.Rigid

public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import CatLib.TensorCategory.Semisimple.FusionConstructors

/-! # A splitting criterion for the fusion center

The center of a fusion category has finite length and finite simple classes.
The induction of the unit is injective. Splitting the adjunction unit at the
tensor unit therefore makes the tensor unit injective. Rigidity then makes
every central object injective, so every composition series splits.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CatLib CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

section Abelian

variable {A : Type*} [Category* A] [Abelian A]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A finite-length abelian category in which all objects are injective is semisimple. -/
theorem semisimple_of_injectives (inj : ∀ Y : A, Injective Y) {X : A} (h : HasFiniteLength X) :
    IsFiniteSemisimple X := by
  apply semisimple_of_split_sequences _ h
  intro S hS _
  let := inj S.X₁
  exact ⟨hS.splittingOfInjective⟩

end Abelian

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [Fintype (SimpleClass C)]

attribute [local instance] centerRigid

variable [IsMultifusionCategory k C] in
/-- The unit component of the central induction adjunction. -/
def inductionUnit : (𝟙_ (Center C)) ⟶ (inductionAdjunction (C := C) k).1.obj (𝟙_ C) :=
  (inductionAdjunction k).2.unit.app _

variable [IsFusionCategory k C]

/-- Splitting the single central morphism from the unit into induction of the unit
is sufficient for the canonical center of a fusion category to be fusion. -/
theorem centerFusion_of_split (hs : IsSplitMono (inductionUnit (C := C) k)) : IsFusionCategory k (Center C) := by
  let I := (inductionAdjunction (C := C) k).1
  let adj : Center.forget C ⊣ I := (inductionAdjunction k).2
  let := FusionCategory.projective k (𝟙_ C)
  let := injective_of_projective (𝟙_ C)
  let ii : Injective (I.obj (𝟙_ C)) := Injective.injective_of_adjoint adj _
  let i := inductionUnit (C := C) k
  let iu : Injective (𝟙_ (Center C)) := {
    factors := fun f g _ => by
      let h := Injective.factorThru (f ≫ i) g
      refine ⟨h ≫ retraction i, ?_⟩
      rw [← Category.assoc, Injective.comp_factorThru, Category.assoc, IsSplitMono.id, Category.comp_id] }
  have inj (Z : Center C) : Injective Z := by
    let t := tensorLeftAdjunction Z (Zᘁ)
    let := (tensorLeftAdjunction (Zᘁ) ((Zᘁ)ᘁ)).isRightAdjoint
    exact Injective.of_iso (ρ_ Z) (Injective.injective_of_adjoint t _)
  let : Finite (SimpleClass (Center C)) := finite_center_simples k
  let : IsMultitensorCategory k (Center C) := {}
  exact IsFusionCategory.ofSemisimple k _ (fun X => semisimple_of_injectives inj (LocallyFinite.finite_length (k := k) X))
    (Center.scalarEnd k (𝟙_ (Center C)) (IsTensorCategory.unit_scalars (k := k) (C := C)))

end CatLib.FusionCenter
