/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:40:24 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Total
public import CatLib.FusionCategory.NondegenerateImage

/-! # Detecting transparent objects after zesting -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] {f : C} (hf : IsFermion f)
variable (nd : IsMugerNondegenerate C)
open DeligneTensorProduct
set_option synthInstance.maxSize 4096


instance braidedFusion : BraidedFusionCategory ℂ (Total hf nd) :=
  BraidedFusionCategory.ofExisting ℂ _

def even (X : C) (p : Centralizes f X) : Piece hf :=
  ⟨false,X,ScalarMonodromy.one_iff.mpr p⟩

def line : Piece hf := even hf f (by
  change (β_ f f).hom ≫ (β_ f f).hom = _
  simp [hf.crossing])

theorem even_centralizes (X : C) (p : Centralizes f X) (Y : Piece hf) :
    Centralizes ((includePiece hf nd).obj (even hf X p)) ((includePiece hf nd).obj Y) ↔
      Centralizes X Y.obj := by
  rw [centralizes_map_iff]
  obtain ⟨a,Y,q⟩ := Y
  cases a <;> exact ⟨fun h => congrArg Piece.hom h, fun h => Piece.ext h⟩

theorem nondegenerate : IsMugerNondegenerate (Total hf nd) := by
  apply (isMugerNondegenerate_iff ℂ).mpr
  intro i h
  obtain ⟨j,rfl⟩ := (labels hf nd).surjective i
  have t (Y : Piece hf) : Centralizes ((includePiece hf nd).obj Y)
      ((includePiece hf nd).obj (label hf j)) :=
    (((transparent_iff_simple ℂ _).mpr h _ trivial).symm.of_mono_right (repIso hf nd j).inv)
  have p : Centralizes f j.rep := (even_centralizes hf nd f _ (label hf j)).mp (t (line hf))
  have u := (isMugerNondegenerate_iff ℂ).mp nd j (fun k =>
    (even_centralizes hf nd j.rep p (label hf k)).mp
      ((t (label hf k)).of_mono_right ((includePiece hf nd).mapIso
        (Piece.iso (X := even hf j.rep p) (Y := label hf j) (Iso.refl _))).hom).symm)
  subst j
  let e : label hf (fusionUnitClass ℂ) ≅ 𝟙_ (Piece hf) := Piece.iso (fusionUnitClassRepIso ℂ)
  exact (SimpleClass.of_rep _).symm.trans ((SimpleClass.of_eq_iff.mpr ⟨repIso hf nd _ ≪≫
    (includePiece hf nd).mapIso e ≪≫ (Functor.Monoidal.εIso _).symm ≪≫
    (fusionUnitClassRepIso ℂ).symm⟩).trans (SimpleClass.of_rep _))

end CatLib.Fermionic.Zest