/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:19:07 +08:00
-/
module

public import CatLib.FusionCategory.RelativeProjection

/-! # Character comparisons for successive transparent condensations

The epimorphic projection fixes the identification of the relative
algebra uniquely. For the second descent it suffices to check the
character on the fiber before composing with the unit comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    {A : C} [MonObj A] [IsCommMonObj A]
    (tr : ∀ X : C, Centralizes X A) (ha : IsConnectedEtaleAlgebraObject k A)
    (dom : IsDominant F) (χ : F.mapMon.obj (Mon.mk A) ⟶ Mon.trivial D)
    (dim : fusionGlobalFPDim (C := C) k / fusionFPDim k A = fusionGlobalFPDim (C := D) k)

local notation "E" => augmentedEquivalence F tr ha dom χ dim

section RelativeAlgebra

variable {B : C} [MonObj B] [IsCommMonObj B] (u : A ⟶ B) [IsMonHom u]
    {Z : Mon D} (f : F.mapMon.obj (Mon.mk B) ⟶ Z)
    (h : F.map u ≫ f.hom = χ.hom ≫ MonObj.one (X := Z.X))
    (hb : IsConnectedEtaleAlgebraObject k B) (hz : IsConnectedEtaleAlgebraObject k Z.X)
    (size : fusionFPDim k B = fusionFPDim k A * fusionFPDim k Z.X)

/-- An identification of the fiber with the expected dimension. -/
def relativeAlgebraIso :
    (E).equiv.functor.mapMon.obj (fromExtension u).toMon ≅ Z := by
  have := relativeAlgebra_isIso_of_fpDim F tr ha dom χ dim u f h hb hz size
  exact asIso (relativeAlgebraMap F tr ha dom χ dim u f h)

/-- The algebra isomorphism is forced by its value on the descent projection. -/
theorem relativeAlgebraIso_unique
    (i : (E).equiv.functor.mapMon.obj (fromExtension u).toMon ≅ Z) :
    i = relativeAlgebraIso F tr ha dom χ dim u f h hb hz size ↔
      (augmentedProjection F tr ha dom χ dim).app (fromExtension u).X ≫
        i.hom.hom = f.hom := by
  have a := augmentedProjection_relativeAlgebraMap F tr ha dom χ dim u f h
  refine ⟨by rintro rfl; exact a, fun e => ?_⟩
  exact Iso.ext (Mon.Hom.ext ((cancel_epi _).mp (e.trans a.symm)))

end RelativeAlgebra

/-- A square between relative algebras commutes if and only if the square
of maps out of the underlying extensions commutes. -/
theorem relativeAlgebraMap_naturality_iff
    {B B' : C} [MonObj B] [MonObj B'] [IsCommMonObj B] [IsCommMonObj B']
    {u : A ⟶ B} {u' : A ⟶ B'} [IsMonHom u] [IsMonHom u']
    (b : B ⟶ B') [IsMonHom b] (w : u ≫ b = u') {Z Z' : Mon D}
    (i : (E).equiv.functor.mapMon.obj (fromExtension u).toMon ⟶ Z)
    (j : (E).equiv.functor.mapMon.obj (fromExtension u').toMon ⟶ Z') (z : Z ⟶ Z') :
    (E).equiv.functor.mapMon.map (fromExtensionMap u u' b w).hom ≫ j = i ≫ z ↔
      F.map b ≫ (augmentedProjection F tr ha dom χ dim).app (fromExtension u').X ≫ j.hom =
        ((augmentedProjection F tr ha dom χ dim).app (fromExtension u).X ≫ i.hom) ≫ z.hom := by
  let q := augmentedProjection F tr ha dom χ dim
  let m := (fromExtensionMap u u' b w).hom.hom
  have n : F.map b ≫ q.app (fromExtension u').X =
      q.app (fromExtension u).X ≫ (E).equiv.functor.map m := by
    rw [show F.map b = F.map ((forget A).map m) from
      congrArg F.map (forget_fromExtensionMap u u' b w).symm]
    exact q.naturality m
  rw [← Category.assoc, n, Category.assoc, Category.assoc]
  constructor
  · intro e
    exact congrArg (q.app (fromExtension u).X ≫ ·) (congrArg Mon.Hom.hom e)
  · intro e
    exact Mon.Hom.ext ((cancel_epi (q.app (fromExtension u).X)).mp e)

variable {P : Type*} [Category* P] [MonoidalCategory P] (T : D ⥤ P) [T.LaxMonoidal]

/-- After postcomposition, a character identity determines the comparison
at the unit of the local module category. -/
theorem postProjection_fiber {X : P} {Y : C} (x : X ⟶ T.obj (F.obj Y))
    (v : Y ⟶ A) (f : X ⟶ 𝟙_ P)
    (h : x ≫ T.map (F.map v ≫ χ.hom) = f ≫ ε T) :
    x ≫ (F ⋙ T).map v ≫ (postProjection F tr ha dom χ dim T).app (𝟙_ (LocalModules A)) =
      f ≫ ε ((E).equiv.functor ⋙ T) := by
  rw [postProjection_unit, comp_ε]
  have e := congrArg (· ≫ T.map (ε (E).equiv.functor)) h
  simp only [Functor.map_comp, Category.assoc] at e
  exact e

end CatLib.LocalModules
