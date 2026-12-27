/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:42:38 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.AbsoluteShift
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing

/-! # Ordinary Ext for a semisimple target

Faitg, Gainutdinov and Schweigert, Example 2.3. Semisimplicity is
only required in the category to which the forgetful functor maps.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe w
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {U : C ⥤ D} [U.PreservesEpimorphisms] (ss : ∀ Y : D, Projective Y)
include ss

omit [Abelian C] [Abelian D] in
/-- The counit supplies a projective presentation when objects of the
target of a faithful right adjoint are projective. -/
theorem enoughProjectives_of_semisimple [U.Faithful] {L : D ⥤ C} (a : L ⊣ U) :
    EnoughProjectives C where
  presentation X := ⟨{
    p := L.obj (U.obj X)
    projective := a.map_projective _ (ss _)
    f := a.counit.app X }⟩

omit [Abelian C] [Abelian D] in
theorem split_epi_map_of_semisimple {X Y : C} (q : X ⟶ Y) [Epi q] :
    IsSplitEpi (U.map q) := by
  let := ss (U.obj Y)
  exact IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 _) (U.map q), Projective.factorThru_comp _ _⟩

omit [U.PreservesEpimorphisms] [Abelian C] in
theorem allowable_of_semisimple {X Y : C} (f : X ⟶ Y) : Allowable U f := by
  let q := factorThruImage (U.map f)
  let i := image.ι (U.map f)
  let := ss (image (U.map f))
  let := ss (cokernel i)
  have se : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
    { exact := ShortComplex.exact_cokernel i }
  let hs := se.splittingOfProjective
  let b := Projective.factorThru (𝟙 _) q
  have e : b ≫ q = 𝟙 _ := Projective.factorThru_comp _ _
  have d : i ≫ hs.r = 𝟙 _ := hs.f_r
  let s : U.obj Y ⟶ U.obj X := hs.r ≫ b
  refine ⟨s, ?_⟩
  have hf : U.map f = q ≫ i := (image.fac (U.map f)).symm
  rw [hf]
  unfold s
  rw [assoc, assoc, ← assoc i, d, id_comp, ← assoc b, e, id_comp]

omit [Abelian C] [Abelian D] in
theorem IsProjectiveRelativeTo.iff_projective [U.Faithful] {X : C} :
    IsProjectiveRelativeTo U X ↔ Projective X := by
  constructor
  · intro h
    exact ⟨fun f q _ => by
      let := split_epi_map_of_semisimple (U := U) ss q
      exact h q f⟩
  · intro h A B q _ f
    have : Epi q := U.epi_of_epi_map inferInstance
    exact ⟨_, Projective.factorThru_comp f q⟩

/-- The ordinary derived-category Ext group in every degree. -/
def Bar.ordinaryExtOfProjectives [U.Faithful] [U.Additive] {L : D ⥤ C} (a : L ⊣ U)
    (k : Type*) [CommRing k] [Linear k C] [HasExt.{w} C] (X Y : C) (n : ℕ)
    (ss : ∀ Y : D, Projective Y) :
    Bar.relativeExt a X k Y n ≃ₗ[k] Abelian.Ext.{w} X Y n :=
  (Bar.resolution a X).absoluteEquiv k Y n fun i =>
    (IsProjectiveRelativeTo.iff_projective (U := U) ss).mp ((Bar.resolution a X).projective i)

/-- The ordinary derived-category Ext group in every degree. -/
def Bar.ordinaryExtEquiv [U.Faithful] [U.Additive] {L : D ⥤ C} (a : L ⊣ U)
    (k : Type*) [CommRing k] [Linear k C] [HasExt.{w} C] (X Y : C) (n : ℕ)
    (ss : ∀ Y : D, IsFiniteSemisimple Y) :
    Bar.relativeExt a X k Y n ≃ₗ[k] Abelian.Ext.{w} X Y n :=
  Bar.ordinaryExtOfProjectives a k X Y n (projective_of_semisimple ss)

end CatLib
