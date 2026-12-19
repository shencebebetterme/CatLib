/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:11:33 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictionMonoidal
public import CatLib.TensorCategory.Module.MoritaCoherence

/-! # Extending a module endofunctor along a generating slice -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionLift
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] endofunctorMonoidalCategory
open Functor.LaxLeftLinear Functor.LeftLinear
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {A B M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} M] [Category.{v} N]
    [MonoidalCategory A] [MonoidalCategory B]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction A M] [MonoidalLeftAction B N]
    (i : A ⥤ B) [i.Monoidal]

variable (I : letI := RestrictAction.action i N; RightExactModuleFunctor A M N k)
local notation "D" => DualModuleCategory A M k
local notation "E" => DualModuleCategory B N k
set_option quotPrecheck false
local notation "J" => (letI := RestrictAction.action i N; I.obj.toFunctor)
/-- Restriction along a module functor with a possibly smaller acting category. -/
def orbit :
    let := RestrictAction.action i N
    E ⥤ RightExactModuleFunctor A M N k := by
  let := RestrictAction.action i N
  exact unmopFunctor _ ⋙ RestrictAction.restrictionExact i N N k ⋙ precompose N I

variable [(orbit i I).IsEquivalence]
local notation "R" => orbit i I

/-- Extend endofunctors of M across I, using the orbit equivalence. -/
def lift : D ⥤ E := by
  let := RestrictAction.action i N
  exact (unmopFunctor _ ⋙ postcompose M I) ⋙ (R).asEquivalence.inverse

local notation "L" => lift i I

def comparison :
    let := RestrictAction.action i N
    (L) ⋙ (R) ≅ unmopFunctor _ ⋙ postcompose M I := by
  let := RestrictAction.action i N
  exact Functor.isoWhiskerLeft (unmopFunctor _ ⋙ postcompose M I)
    (R).asEquivalence.counitIso

local notation "u" => comparison i I

def atSlice (X : D) (m : M) :
    ((L).obj X).unmop.obj.toFunctor.obj ((J).obj m) ≅ (J).obj (X.unmop.obj.toFunctor.obj m) := by
  let := RestrictAction.action i N
  exact (((rightExactModuleFunctor A M N k).ι ⋙ ModuleFunctor.forget).mapIso
    ((u).app X)).app m

theorem hom_ext {X Y : E} {f g : X ⟶ Y}
    (w : ∀ m, f.unmop.hom.hom.app ((J).obj m) = g.unmop.hom.hom.app ((J).obj m)) :
    f = g := by
  let := RestrictAction.action i N
  apply (R).map_injective
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  exact NatTrans.ext (funext w)

def unit : 𝟙_ (E) ≅ (L).obj (𝟙_ (D)) := by
  let := RestrictAction.action i N
  let z := (precompose N I).mapIso (RestrictAction.restrictionUnitIso i N k).symm
  exact (R).preimageIso (z ≪≫ compId I ≪≫ (idComp I).symm ≪≫ ((u).app _).symm)

def mul (X Y : D) : (L).obj X ⊗ (L).obj Y ≅ (L).obj (X ⊗ Y) := by
  let := RestrictAction.action i N
  let P := ((L).obj X).unmop
  let Q := ((L).obj Y).unmop
  let K := RestrictAction.restrictionExact i N N k
  let z : K.obj (Q ⊗ P) ≅ K.obj Q ⊗ K.obj P :=
    ObjectProperty.isoMk _ (RestrictAction.compIso i Q.obj P.obj).symm
  exact (R).preimageIso ((precompose N I).mapIso z ≪≫
    (compAssoc I (K.obj Q) (K.obj P)).symm ≪≫
    (postcompose M (K.obj P)).mapIso ((u).app Y) ≪≫
    compAssoc Y.unmop I (K.obj P) ≪≫
    (precompose N Y.unmop).mapIso ((u).app X) ≪≫
    (compAssoc Y.unmop X.unmop I).symm ≪≫ ((u).app _).symm)

local notation "v₀" => atSlice i I

theorem unit_app (m : M) :
    (unit i I).hom.unmop.hom.hom.app ((J).obj m) ≫ (v₀ (𝟙_ (D)) m).hom =
      𝟙 ((J).obj m) := by
  let := RestrictAction.action i N
  let F := (rightExactModuleFunctor A M N k).ι ⋙ ModuleFunctor.forget
  change (F.map ((R).map (unit i I).hom)).app m ≫ _ = _
  unfold unit
  rw [Functor.preimageIso_hom,Functor.map_preimage]
  change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (v₀ (𝟙_ (D)) m).inv) ≫ _ = _
  simp
  rfl

theorem mul_app (X Y : D) (m : M) :
    (mul i I X Y).hom.unmop.hom.hom.app ((J).obj m) ≫ (v₀ (X ⊗ Y) m).hom =
      ((L).obj X).unmop.obj.toFunctor.map (v₀ Y m).hom ≫
        (v₀ X (Y.unmop.obj.toFunctor.obj m)).hom := by
  let := RestrictAction.action i N
  let F := (rightExactModuleFunctor A M N k).ι ⋙ ModuleFunctor.forget
  change (F.map ((R).map (mul i I X Y).hom)).app m ≫ _ = _
  unfold mul
  rw [Functor.preimageIso_hom,Functor.map_preimage]
  change (𝟙 _ ≫ 𝟙 _ ≫ ((L).obj X).unmop.obj.toFunctor.map (v₀ Y m).hom ≫
    𝟙 _ ≫ (v₀ X (Y.unmop.obj.toFunctor.obj m)).hom ≫ 𝟙 _ ≫ (v₀ (X ⊗ Y) m).inv) ≫ _ = _
  simp

theorem natural {X Y : D} (f : X ⟶ Y) (m : M) :
    ((L).map f).unmop.hom.hom.app ((J).obj m) ≫ (v₀ Y m).hom =
      (v₀ X m).hom ≫ (J).map (f.unmop.hom.hom.app m) := by
  let := RestrictAction.action i N
  exact NatTrans.congr_app (congrArg (fun a => a.hom.hom)
    ((u).hom.naturality f)) m

theorem natural_obj (X : D) {m n : M} (f : m ⟶ n) :
    ((L).obj X).unmop.obj.toFunctor.map ((J).map f) ≫ (v₀ X n).hom =
      (v₀ X m).hom ≫ (J).map (X.unmop.obj.toFunctor.map f) := by
  let := RestrictAction.action i N
  exact ((u).hom.app X).hom.hom.naturality f

end CatLib.ExtensionLift
