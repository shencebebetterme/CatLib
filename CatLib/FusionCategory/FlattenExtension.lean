/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:41:33 +08:00
-/
module

public import CatLib.FusionCategory.SequentialCondensation
public import CatLib.TensorCategory.LocalModule.Restriction

/-! # Canonical flattening along an algebra morphism

This is the existing sequential equivalence followed by restriction
along the canonical isomorphism from the recovered ambient algebra.
The resulting functor preserves the underlying carrier definitionally.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {A B : C}
    [MonObj A] [IsCommMonObj A] [MonObj B] [IsCommMonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (u : A ⟶ B) [IsMonHom u]

/-- The equivalence supplied by restricting along an algebra isomorphism. -/
def restrictionEquivalence (k : Type*) [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {A B : C}
    [MonObj A] [IsCommMonObj A] [MonObj B] [IsCommMonObj B]
    (i : A ⟶ B) [IsMonHom i] [IsIso i] :
    LinearBraidedEquivalence k (LocalModules B) (LocalModules A) where
  equiv := (restrictScalars i).asEquivalence
  braided := restrictScalarsBraided i
  additive := inferInstanceAs (restrictScalars i).Additive
  linear := inferInstanceAs ((restrictScalars i).Linear k)

/-- Flatten a local module over the relative algebra of B to a local
module over B itself. The given algebra map supplies the restriction. -/
def flattenExtension :
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    LinearBraidedEquivalence k (LocalModules (fromExtension u).X) (LocalModules B) := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let d : Under (CommMon.mk A) := Under.mk
    (CommMon.homMk (A := CommMon.mk A) (B := CommMon.mk B) {hom := u})
  let D := fromExtension u
  let R := (ambientAlgebra A).obj D
  let i : R ≅ CommMon.mk B := (Under.forget _).mapIso (fromExtensionIso d)
  let f : B ⟶ R.X := i.inv.hom.hom
  letI : IsMonHom f := i.inv.hom.isMonHom_hom
  letI : IsIso f := by
    change IsIso ((CommMon.forget C).map i.inv)
    infer_instance
  exact (sequentialLinearEquivalence A D k).trans (restrictionEquivalence k f)

theorem flattenExtension_carrier :
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    ∀ M, ((flattenExtension ha u).equiv.functor.obj M).obj.A = M.obj.A.obj.A := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  exact fun _ => rfl

end CatLib.LocalModules
