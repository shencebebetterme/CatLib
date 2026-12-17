/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:45:15 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligne
public import Mathlib.CategoryTheory.Adjunction.Limits

/-! # Transporting the target of a relative Deligne product

If `B : M × N ⥤ P` is universal for balanced right-exact bifunctors
and `J : P ⥤ Q` is a linear equivalence, the same universal property
holds for `B ⋙ J`. The balancing is transported by applying `J`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Functor
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {P Q : Type*} [Category* P] [Category* Q] [Abelian P] [Abelian Q]
  [Linear k P] [Linear k Q] (J : P ⥤ Q) [J.IsEquivalence] [J.Linear k]
  (D : Type*) [Category* D] [Abelian D] [Linear k D]

/-- Restrict right-exact linear functors along a linear equivalence. -/
def rightExactPrecomposition :
    RightExactLinearFunctor k Q D ⥤ RightExactLinearFunctor k P D :=
  (rightExactLinear k P D).lift ((rightExactLinear k Q D).ι ⋙ (Functor.whiskeringLeft P Q D).obj J)
    (fun F => rightExactLinear_comp k D (F := J) (G := F.obj)
      ⟨inferInstanceAs (PreservesFiniteColimits J), inferInstance⟩ F.property)

instance : (rightExactPrecomposition k J D).IsEquivalence := by
  let R := (Functor.whiskeringLeft P Q D).obj J
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro F G f g e
    apply ObjectProperty.hom_ext
    apply R.map_injective
    exact congrArg ((rightExactLinear k P D).ι.map) e
  · intro F G f
    obtain ⟨g,h⟩ := R.map_surjective (X := F.obj) (Y := G.obj) f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ h⟩
  · intro F
    let e := J.asEquivalence
    let : e.functor.Linear k := inferInstanceAs (J.Linear k)
    let G : RightExactLinearFunctor k Q D :=
      ⟨e.inverse ⋙ F.obj, rightExactLinear_comp k D (F := e.inverse) (G := F.obj)
        ⟨inferInstanceAs (PreservesFiniteColimits e.inverse), inferInstance⟩ F.property⟩
    exact ⟨G,⟨ObjectProperty.isoMk _ ((Functor.associator J e.inverse F.obj).symm ≪≫
      isoWhiskerRight e.unitIso.symm F.obj ≪≫ F.obj.leftUnitor)⟩⟩

namespace RelativeDeligneTensorProduct
universe v u
variable {k} {C M N : Type*} [Category* C] [Category* M] [Category* N] [MonoidalCategory C]
  [MonoidalRightAction C M] [MonoidalLeftAction C N]
  [Abelian M] [Abelian N] [Linear k M] [Linear k N]
  (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)

/-- A linear equivalence of the target preserves the balanced universal property. -/
def ofTargetEquivalence (J : P ⥤ Q) [J.IsEquivalence] [J.Linear k] :
    RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := Q) k where
  tensor := (relativeDeligneRestriction Q k T.tensor).obj
    ⟨J, inferInstanceAs (PreservesFiniteColimits J), inferInstance⟩
  universal D _ _ _ := by
    let := T.universal D
    exact inferInstanceAs ((rightExactPrecomposition k J D ⋙
      relativeDeligneRestriction D k T.tensor).IsEquivalence)

end RelativeDeligneTensorProduct
end CatLib
