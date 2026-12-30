/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:54:54 +08:00
-/
module

public import CatLib.FusionCategory.CondensationTransport
public import CatLib.FusionCategory.FlattenExtension
public import CatLib.TensorCategory.LocalModule.LiftComparisons

/-! # Forgetful squares for transport and flattening

The underlying-object identifications for transport and for flattening
are monoidal. Their components are identities, and the unit maps on
underlying objects are the chosen algebra isomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {A : C} [MonObj A] [IsCommMonObj A]

section Transport
variable {D : Type*} [Category* D] [FusionCategory k D] [BraidedCategory D]
    {Z : D} [MonObj Z] [IsCommMonObj Z] (E : LinearBraidedEquivalence k C D)
    (sep : IsSeparableAlgebraObject A)
    (i : E.equiv.functor.mapMon.obj (Mon.mk A) ≅ Mon.mk Z)

local notation "M" => E.condensationEquivalence (A := A) (B := Z) sep i

theorem condensation_unit :
    (forget Z).map (ε (M).equiv.functor) = i.inv.hom := by
  let F := E.equiv.functor
  let f : Z ⟶ F.obj A := i.inv.hom
  let : IsMonHom f := i.inv.isMonHom_hom
  let : IsIso f := (Mon.forget D).map_isIso i.inv
  let := mapBraided F sep
  exact (forget_comp_restrictScalars_unit f (map F A)).trans
    ((congrArg (f ≫ ·) (forget_map_unit F sep)).trans (Category.comp_id _))

/-- The underlying objects of the transported actions are the original
underlying objects sent along the ambient equivalence. -/
def condensationForget :
    forget A ⋙ E.equiv.functor ≅ (M).equiv.functor ⋙ forget Z :=
  Iso.refl _

instance condensationForget_monoidal :
    (condensationForget E sep i).hom.IsMonoidal := by
  let F := E.equiv.functor
  let f : Z ⟶ F.obj A := i.inv.hom
  let : IsMonHom f := i.inv.isMonHom_hom
  let : IsIso f := (Mon.forget D).map_isIso i.inv
  let := mapBraided F sep
  constructor
  · change ε (forget A ⋙ F) ≫ 𝟙 _ = ε (forget Z) ≫ (forget Z).map (ε (M).equiv.functor)
    rw [Category.comp_id,condensation_unit,forget_ε]
    exact (compOne_map (A := A) F).trans (IsMonHom.one_hom f).symm
  · intro X Y
    change μ (forget A ⋙ F) X Y ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ ((M).equiv.functor ⋙ forget Z) X Y
    rw [Category.comp_id,tensorHom_id,id_whiskerRight,Category.id_comp]
    exact (forget_map_tensor F sep X Y).symm.trans
      (forget_comp_restrictScalars_tensor f (map F A) X Y).symm

end Transport

variable [IsAlgClosed k] {B : C} [MonObj B] [IsCommMonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (u : A ⟶ B) [IsMonHom u]
local notation "L" => fromExtension u
local notation "R" => flattenExtension ha u

theorem flattenExtension_unit :
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    (forget B).map (ε (R).equiv.functor) = 𝟙 B := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let d : Under (CommMon.mk A) := Under.mk
    (CommMon.homMk (A := CommMon.mk A) (B := CommMon.mk B) {hom := u})
  let V := (ambientAlgebra A).obj (L)
  let i : V ≅ CommMon.mk B := (Under.forget _).mapIso (fromExtensionIso d)
  let f : B ⟶ V.X := i.inv.hom.hom
  let : IsMonHom f := i.inv.hom.isMonHom_hom
  let : IsIso f := (CommMon.forget C).map_isIso i.inv
  let := V.comm
  exact (forget_comp_restrictScalars_unit f (flattenLocal A (L))).trans (Category.comp_id _)

/-- Flattening the local action does not change its ambient carrier. -/
def flattenExtensionForget :
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    (R).equiv.functor ⋙ forget B ≅ forget (L).X ⋙ forget A := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  exact Iso.refl _

theorem flattenExtensionForget_monoidal :
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    (flattenExtensionForget ha u).hom.IsMonoidal := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let d : Under (CommMon.mk A) := Under.mk
    (CommMon.homMk (A := CommMon.mk A) (B := CommMon.mk B) {hom := u})
  let V := (ambientAlgebra A).obj (L)
  let i : V ≅ CommMon.mk B := (Under.forget _).mapIso (fromExtensionIso d)
  let f : B ⟶ V.X := i.inv.hom.hom
  let : IsMonHom f := i.inv.hom.isMonHom_hom
  let : IsIso f := (CommMon.forget C).map_isIso i.inv
  let := V.comm
  constructor
  · change (ε (forget B) ≫ (forget B).map (ε (R).equiv.functor)) ≫ 𝟙 _ = ε (forget (L).X ⋙ forget A)
    rw [Category.comp_id,flattenExtension_unit,forget_ε]
    exact (IsMonHom.one_hom f).trans
      ((forget_ε V.X).symm.trans (unit_flattenLocal A (L)))
  · intro X Y
    change μ ((R).equiv.functor ⋙ forget B) X Y ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (forget (L).X ⋙ forget A) X Y
    rw [Category.comp_id,tensorHom_id,id_whiskerRight,Category.id_comp]
    exact (forget_comp_restrictScalars_tensor f (flattenLocal A (L)) X Y).trans
      (quotient_flattenTensorator A (L) X Y)

end CatLib.LocalModules
