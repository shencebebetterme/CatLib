/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:53:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarDifferential
public import CatLib.TensorCategory.Module.AlgebraObjects
public import Mathlib.CategoryTheory.Abelian.LeftDerived

/-! # Split surjectivity for comparisons of projective resolutions

Separable multiplication is a split epimorphism of bimodules. In the
localization argument of Proposition 3.1, any lift of a split epimorphism
between projective resolutions induces a split epimorphism on homology
after applying an additive functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

/-- The rightmost multiplication on the first bar term is split in
bimodules precisely when the algebra is separable. -/
theorem separable_iff_split {C : Type*} [Category* C] [MonoidalCategory C]
    (B : C) [MonObj B] :
    IsSeparableAlgebraObject B ↔ IsSplitEpi (Bar.last B (Bimod.regular (Mon.mk B))) := by
  let f := Bar.last B (Bimod.regular (Mon.mk B))
  constructor
  · rintro ⟨s, ⟨hl,hr⟩, h⟩
    exact IsSplitEpi.mk' {
      section_ := { hom := s, left_act_hom := hl, right_act_hom := hr }
      id := Bimod.hom_ext _ _ h }
  · intro hs
    refine ⟨(section_ f).hom, ⟨(section_ f).left_act_hom, (section_ f).right_act_hom⟩, ?_⟩
    exact congrArg (fun u => u.hom) (IsSplitEpi.id f)

variable {A D : Type*} [Category* A] [Category* D] [Abelian A] [Abelian D]
    [HasProjectiveResolutions A] {X Y : A} (F : A ⥤ D) [F.Additive] (n : ℕ)
    (f : X ⟶ Y) (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (φ : P.complex ⟶ Q.complex) (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f)

include comm in
/-- Conjugate the map of bar homologies by the two derived-functor identifications. -/
theorem homology_lift_eq :
    (F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map φ =
      (P.isoLeftDerivedObj F n).inv ≫ (F.leftDerived n).map f ≫
        (Q.isoLeftDerivedObj F n).hom := by
  rw [ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q φ comm F n,
    Iso.inv_hom_id_assoc]

include comm in
theorem homology_lift_split [IsSplitEpi f] :
    IsSplitEpi ((F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map φ) := by
  rw [homology_lift_eq F n f P Q φ comm]
  infer_instance

include comm in
/-- Localizing the inside slots gives an isomorphism whenever the
resulting comparison lifts an isomorphism on the resolved objects. -/
theorem homology_lift_iso [IsIso f] :
    IsIso ((F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map φ) := by
  rw [homology_lift_eq F n f P Q φ comm]
  infer_instance

end CatLib.Frobenius.Hochschild
