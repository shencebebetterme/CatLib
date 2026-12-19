/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:14:37 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExtensionMonoidal

/-! # Monoidal uniqueness of extensions along a generating slice -/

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
variable [(orbit i I).IsEquivalence]
local notation "R" => orbit i I
local notation "L" => lift i I
local notation "v₀" => atSlice i I
local notation "μ₀" => mul i I
local notation "ε₀" => unit i I

abbrev underlying : M ⥤ N := J

open Functor.LaxMonoidal
variable (F : DualModuleCategory A M k ⥤ DualModuleCategory B N k) [F.Monoidal]
    (t : ∀ X : DualModuleCategory A M k, (underlying i I) ⋙ (F.obj X).unmop.obj.toFunctor ≅
        X.unmop.obj.toFunctor ⋙ (underlying i I))

local notation "T₀" => (letI := RestrictAction.action i N; unmopFunctor _ ⋙ postcompose M I)

/-- A tensor functor with a coherent comparison on the generating slice
agrees monoidally with the lift. -/
theorem unique
    (lin : letI := RestrictAction.action i N
      ∀ X, IsModuleNatTrans A (F := ((R).obj (F.obj X)).obj.toFunctor)
        (G := ((T₀).obj X).obj.toFunctor) (t X).hom)
    (nat : ∀ {X Y} (g : X ⟶ Y) m,
      (F.map g).unmop.hom.hom.app ((J).obj m) ≫ (t Y).hom.app m =
        (t X).hom.app m ≫ (J).map (g.unmop.hom.hom.app m))
    (one : ∀ m, (ε F).unmop.hom.hom.app ((J).obj m) ≫ (t (𝟙_ (D))).hom.app m = 𝟙 _)
    (two : ∀ X Y m, (μ F X Y).unmop.hom.hom.app ((J).obj m) ≫ (t (X ⊗ Y)).hom.app m =
      (F.obj X).unmop.obj.toFunctor.map ((t Y).hom.app m) ≫
        (t X).hom.app (Y.unmop.obj.toFunctor.obj m)) :
    ∃ z : F ≅ (L), z.hom.IsMonoidal ∧
      ∀ X m, (z.hom.app X).unmop.hom.hom.app ((J).obj m) ≫ (v₀ X m).hom = (t X).hom.app m := by
  let := RestrictAction.action i N
  let a : F ⋙ (R) ≅ (T₀) := by
    refine NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (ModuleFunctor.isoMk
      (t X) (lin X) (IsModuleNatTrans.inv (C := A)
        (F := ((R).obj (F.obj X)).obj.toFunctor) (G := ((T₀).obj X).obj.toFunctor)
        (t X) (lin X)))) ?_
    intro X Y g
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact NatTrans.ext (funext (nat g))
  let W := (Functor.whiskeringRight (D) _ _).obj (R)
  let z : F ≅ (L) := W.preimageIso (a ≪≫ (comparison i I).symm)
  have w (X : D) (m : M) :
      (z.hom.app X).unmop.hom.hom.app ((J).obj m) ≫ (v₀ X m).hom = (t X).hom.app m := by
    have h : W.map z.hom ≫ (comparison i I).hom = a.hom := by
      unfold z
      rw [Functor.preimageIso_hom,Functor.map_preimage,Iso.trans_hom,Iso.symm_hom,
        Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact NatTrans.congr_app (congrArg (fun g => g.hom.hom) (NatTrans.congr_app h X)) m
  refine ⟨z,?_,w⟩
  constructor
  · apply hom_ext i I
    intro m
    apply (cancel_mono (v₀ (𝟙_ (D)) m).hom).mp
    change ((ε F).unmop.hom.hom.app ((J).obj m) ≫
      (z.hom.app (𝟙_ (D))).unmop.hom.hom.app ((J).obj m)) ≫ _ =
        (ε₀).hom.unmop.hom.hom.app ((J).obj m) ≫ _
    rw [Category.assoc,w,one,unit_app]
    rfl
  · intro X Y
    apply hom_ext i I
    intro m
    apply (cancel_mono (v₀ (X ⊗ Y) m).hom).mp
    change ((μ F X Y).unmop.hom.hom.app ((J).obj m) ≫
      (z.hom.app (X ⊗ Y)).unmop.hom.hom.app ((J).obj m)) ≫ _ =
        (((F.obj X).unmop.obj.toFunctor.map ((z.hom.app Y).unmop.hom.hom.app ((J).obj m)) ≫
          (z.hom.app X).unmop.hom.hom.app (((L).obj Y).unmop.obj.toFunctor.obj ((J).obj m))) ≫
        (μ₀ X Y).hom.unmop.hom.hom.app ((J).obj m)) ≫ _
    rw [Category.assoc,w,two,Category.assoc,mul_app,Category.assoc,← Category.assoc
      ((z.hom.app X).unmop.hom.hom.app _),
      ← (z.hom.app X).unmop.hom.hom.naturality (v₀ Y m).hom,Category.assoc,w,
      ← Category.assoc,← CategoryTheory.Functor.map_comp,w]

end CatLib.ExtensionLift
