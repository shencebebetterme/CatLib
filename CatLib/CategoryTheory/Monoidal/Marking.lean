/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:46:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Tensor markings with the same essential image

Two fully faithful linear tensor functors `F : B ⥤ C` and `J : D ⥤ C`
with the same essential image determine a linear monoidal equivalence
`e : B ≌ D` together with a monoidal natural isomorphism `e.functor ⋙ J ≅ F`.
The proof uses Mathlib's lift through the essential image. The comparison
with `F` determines the unit and tensorators of the lift by full faithfulness.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false

variable {B D C : Type*} [Category* B] [Category* D] [Category* C]

/-- Lift a strong monoidal structure along a factorization `G ⋙ J ≅ F`
when `J` is fully faithful and strong monoidal. The given isomorphism
itself is monoidal for the resulting structure on `G`. -/
theorem exists_monoidal_lift [MonoidalCategory B] [MonoidalCategory D] [MonoidalCategory C]
    (G : B ⥤ D) (J : D ⥤ C) [J.Full] [J.Faithful] [J.Monoidal]
    {F : B ⥤ C} [F.Monoidal] (i : G ⋙ J ≅ F) :
    ∃ _ : G.Monoidal, i.hom.IsMonoidal := by
  let : (G ⋙ J).Monoidal := Functor.Monoidal.transport i.symm
  let e : 𝟙_ D ≅ G.obj (𝟙_ B) := J.preimageIso ((εIso J).symm ≪≫ εIso (G ⋙ J))
  let m (X Y : B) : G.obj X ⊗ G.obj Y ≅ G.obj (X ⊗ Y) :=
    J.preimageIso ((μIso J (G.obj X) (G.obj Y)).symm ≪≫ μIso (G ⋙ J) X Y)
  have he : ε J ≫ J.map e.hom = ε (G ⋙ J) := by
    change (εIso J).hom ≫ J.map (J.preimage ((εIso J).inv ≫ (εIso (G ⋙ J)).hom)) = _
    rw [J.map_preimage, Iso.hom_inv_id_assoc]
    rfl
  have hm (X Y : B) :
      μ J (G.obj X) (G.obj Y) ≫ J.map (m X Y).hom = μ (G ⋙ J) X Y := by
    let a := μIso J (G.obj X) (G.obj Y)
    change a.hom ≫ J.map (J.preimage (a.inv ≫ (μIso (G ⋙ J) X Y).hom)) = _
    rw [J.map_preimage, Iso.hom_inv_id_assoc]
    rfl
  let : G.LaxMonoidal :=
    laxMonoidalOfComposite G J e.hom (fun X Y => (m X Y).hom) he hm
  let : IsIso (ε G) := e.isIso_hom
  let (X Y : B) : IsIso (μ G X Y) := (m X Y).isIso_hom
  refine ⟨Functor.Monoidal.ofLaxMonoidal G, ?_⟩
  constructor
  · change (ε J ≫ J.map e.hom) ≫ i.hom.app (𝟙_ B) = ε F
    rw [he, transport_ε i.symm]
    simp
  · intro X Y
    change (μ J (G.obj X) (G.obj Y) ≫ J.map (m X Y).hom) ≫ i.hom.app (X ⊗ Y) = _
    rw [hm, transport_μ i.symm]
    simp

/-- If `J` is faithful and both `J` and `G ⋙ J` are linear, then `G`
preserves scalar multiplication on every morphism space. -/
theorem linear_of_comp_faithful (k : Type*) [Semiring k]
    [Preadditive B] [Preadditive D] [Preadditive C] [Linear k B] [Linear k D] [Linear k C]
    (G : B ⥤ D) (J : D ⥤ C) [J.Faithful] [J.Linear k] [(G ⋙ J).Linear k] :
    G.Linear k where
  map_smul f r := J.map_injective (by
    rw [J.map_smul]
    exact (G ⋙ J).map_smul r f)

/-- Markings with the same essential image agree up to a linear monoidal
equivalence and a monoidal natural isomorphism over the ambient category. -/
theorem exists_marking_factor (k : Type*) [Semiring k]
    [MonoidalCategory B] [MonoidalCategory D] [MonoidalCategory C]
    [Preadditive B] [Preadditive D] [Preadditive C] [Linear k B] [Linear k D] [Linear k C]
    (F : B ⥤ C) (J : D ⥤ C)
    [F.Monoidal] [F.Linear k] [F.Additive] [F.Full] [F.Faithful]
    [J.Monoidal] [J.Linear k] [J.Additive] [J.Full] [J.Faithful]
    (h : ∀ Y, F.essImage Y ↔ J.essImage Y) :
    ∃ e : B ≌ D, ∃ _ : e.functor.Additive, ∃ _ : e.functor.Linear k,
      ∃ _ : e.functor.Monoidal, ∃ i : e.functor ⋙ J ≅ F, i.hom.IsMonoidal := by
  have into (X : B) : J.essImage (F.obj X) := (h _).mp (F.obj_mem_essImage X)
  let G := Functor.essImage.liftFunctor F J into
  let i : G ⋙ J ≅ F := Functor.essImage.liftFunctorCompIso F J into
  let : G.Faithful := i.faithful_of_comp
  let : G.Full := Functor.Full.of_comp_faithful_iso i
  let : G.EssSurj := ⟨fun Y => by
    obtain ⟨X,⟨a⟩⟩ := (h _).mpr (J.obj_mem_essImage Y)
    exact ⟨X,⟨J.preimageIso (i.app X ≪≫ a)⟩⟩⟩
  let : G.IsEquivalence := {}
  let : (G ⋙ J).Additive := Functor.additive_of_iso i.symm
  let : (G ⋙ J).Linear k := Functor.linear_of_iso k i.symm
  obtain ⟨m,hm⟩ := exists_monoidal_lift G J i
  exact ⟨G.asEquivalence, Functor.additive_of_comp_faithful G J,
    linear_of_comp_faithful k G J, m, i, hm⟩

end CatLib
