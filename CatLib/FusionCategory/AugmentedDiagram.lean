/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:27:44 +08:00
-/
module

public import CatLib.FusionCategory.AugmentedInStages
public import CatLib.TensorCategory.Condensation.ExtensionDiagram

/-! # Natural identification after augmented descent

A natural family of fiber maps determines a natural isomorphism on the
diagram of relative algebras as soon as the dimensions match. Each
component is characterized by compatibility with the quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] [IsAlgClosed k] {C D J : Type*}
    [Category* C] [Category* D] [Category* J]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    {A : C} [MonObj A] [IsCommMonObj A]
    (tr : ∀ X : C, Centralizes X A) (ha : IsConnectedEtaleAlgebraObject k A)
    (dom : IsDominant F) (χ : F.mapMon.obj (Mon.mk A) ⟶ Mon.trivial D)
    (dim : fusionGlobalFPDim (C := C) k / fusionFPDim k A = fusionGlobalFPDim (C := D) k)
    (B : J ⥤ Mon C) [∀ i, IsCommMonObj (B.obj i).X]
    (u : (Functor.const J).obj (Mon.mk A) ⟶ B) {Z : J ⥤ Mon D}
    (f : B ⋙ F.mapMon ⟶ Z)
    (h : ∀ i, F.map (u.app i).hom ≫ (f.app i).hom = χ.hom ≫ MonObj.one (X := (Z.obj i).X))
    (hb : ∀ i, IsConnectedEtaleAlgebraObject k (B.obj i).X)
    (hz : ∀ i, IsConnectedEtaleAlgebraObject k (Z.obj i).X)
    (size : ∀ i, fusionFPDim k (B.obj i).X = fusionFPDim k A * fusionFPDim k (Z.obj i).X)

local notation "E" => augmentedEquivalence F tr ha dom χ dim

/-- Fiberwise descent identifies the entire diagram of relative algebras. -/
def relativeDiagramIso : relativeDiagram B u ⋙ (E).equiv.functor.mapMon ≅ Z := by
  let e (i : J) := relativeAlgebraIso F tr ha dom χ dim (u.app i).hom (f.app i)
    (h i) (hb i) (hz i) (size i)
  have q (i : J) : (augmentedProjection F tr ha dom χ dim).app
      (fromExtension (A := A) (u.app i).hom).X ≫ (e i).hom.hom = (f.app i).hom :=
    (relativeAlgebraIso_unique F tr ha dom χ dim (u.app i).hom (f.app i)
      (h i) (hb i) (hz i) (size i) (e i)).mp rfl
  refine NatIso.ofComponents e ?_
  intro i j p
  apply (relativeAlgebraMap_naturality_iff F tr ha dom χ dim
    (B.map p).hom (relativeDiagram_w B u p) (e i).hom (e j).hom (Z.map p)).mpr
  rw [q, q]
  exact congrArg Mon.Hom.hom (f.naturality p)

/-- The same quotient condition gives uniqueness as a natural isomorphism. -/
theorem relativeDiagramIso_unique (i : relativeDiagram B u ⋙ (E).equiv.functor.mapMon ≅ Z) :
    i = relativeDiagramIso F tr ha dom χ dim B u f h hb hz size ↔
      ∀ j, (augmentedProjection F tr ha dom χ dim).app (fromExtension (A := A) (u.app j).hom).X ≫
        (i.hom.app j).hom = (f.app j).hom := by
  have e (j : J) := relativeAlgebraIso_unique F tr ha dom χ dim (u.app j).hom (f.app j)
    (h j) (hb j) (hz j) (size j) (i.app j)
  constructor
  · intro p j
    exact (e j).mp (congrArg (fun w => Iso.app w j) p)
  · intro p
    exact Iso.ext (NatTrans.ext (funext fun j => congrArg Iso.hom ((e j).mpr (p j))))

end CatLib.LocalModules
