/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:10:27 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaComposition
public import CatLib.TensorCategory.Module.MoritaEquivalence

/-! # Morita transport reflects equivalences of module categories

For faithful exact M, postcomposition induces an equivalence on each
Hom category. Pulling back an equivalence and its inverse gives inverse
module functors between the original categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite RightExactModuleFunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

universe u v w z t
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    {P : Type t} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
    [LinearModuleCategory C P k] [FiniteAbelianCategory k P]
    (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N)
    (exactP : IsExactModuleAction C P) (faithful : IsFaithfulModuleCategory C M)

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "K" => RightExactModuleFunctor C M N k
local notation "L" => RightExactModuleFunctor C M P k
attribute [local instance] RightExactModuleFunctor.abelian

include exactM faithful in
/-- Pull back an inverse law through the fully faithful postcomposition functor. -/
def reflectInverse
    (x : RightExactModuleFunctor D K L k) (y : RightExactModuleFunctor D L K k)
    (f : RightExactModuleFunctor C N P k) (g : RightExactModuleFunctor C P N k)
    (a : (moritaHom k M exactN exactP).obj f ≅ x) (b : (moritaHom k M exactP exactN).obj g ≅ y)
    (i : x.obj.comp y.obj ≅ ModuleFunctor.id D K) :
    f.obj.toFunctor ⋙ g.obj.toFunctor ≅ 𝟭 N := by
  let u : (postcompose K y).obj x ≅ 𝟙_ (RightExactModuleFunctor D K K k) :=
    ObjectProperty.isoMk _ i
  let t : (moritaHom k M exactN exactN).obj ((postcompose N g).obj f) ≅
      (moritaHom k M exactN exactN).obj (𝟙_ (RightExactModuleFunctor C N N k)) :=
    (moritaHomCompIso k M exactN exactP exactN f g).symm ≪≫
      (postcompose K _).mapIso a ≪≫ (precompose K x).mapIso b ≪≫ u ≪≫
      (moritaHomUnitIso k M exactN).symm
  let e := moritaHomEquivalence k M exactM exactN exactN faithful
  let r := e.fullyFaithfulFunctor.preimageIso t
  exact ModuleFunctor.forget.mapIso ((rightExactModuleFunctor C N N k).ι.mapIso r)

include exactM exactN exactP faithful in
/-- If the categories of module functors out of M are equivalent over the
reverse dual, the original module categories are equivalent over C. -/
def reflectModuleEquivalence (E : ModuleEquivalence D K L) : ModuleEquivalence C N P := by
  let d := reverseFiniteMultitensorOfExact k exactM
  let := precompositionLinearModuleCategory k exactM exactN
  let := precompositionLinearModuleCategory k exactM exactP
  let : E.toFunctor.Linear k := ModuleFunctor.linearOfAction k E.toModuleFunctor
  let x : RightExactModuleFunctor D K L k :=
    ⟨E.toModuleFunctor, ModuleFunctor.equiv_rightExactLinear k E⟩
  let y : RightExactModuleFunctor D L K k :=
    ⟨E.inverse.toModuleFunctor, ModuleFunctor.inverse_rightExactLinear k E⟩
  let A := moritaHomEquivalence k M exactM exactN exactP faithful
  let B := moritaHomEquivalence k M exactM exactP exactN faithful
  let f := A.inverse.obj x
  let g := B.inverse.obj y
  let a := A.counitIso.app x
  let b := B.counitIso.app y
  let u := reflectInverse k exactM exactN exactP faithful x y f g a b E.unitIso.symm
  let v := reflectInverse k exactM exactP exactN faithful y x g f b a E.counitIso
  let e := CategoryTheory.Equivalence.mk f.obj.toFunctor g.obj.toFunctor u.symm v
  let : f.obj.toFunctor.IsEquivalence := inferInstanceAs e.functor.IsEquivalence
  exact { toModuleFunctor := f.obj }

end CatLib.DualModuleCategory
