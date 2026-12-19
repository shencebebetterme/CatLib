/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:34:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.InducedPairIso
public import CatLib.TensorCategory.Module.RelativeDeligneDominance

/-! # Induced module structure from a balanced comparison -/

@[expose] public section
noncomputable section
namespace CatLib.InducedModule
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open FiniteTensorCategory FreeModulePresentation
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {A B M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction A M] [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (i : A ⥤ B) [i.Monoidal]
    (I : letI := RestrictAction.action i N; RightExactModuleFunctor A M N k)
set_option quotPrecheck false
local notation "J" => ExtensionLift.underlying i I
local notation "R" => paired i I
variable {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
    [MonoidalLeftAction B P] [LinearModuleCategory B P k]
    (I' : letI := RestrictAction.action i P; RightExactModuleFunctor A M P k)
    (H : N ⥤ P)
    (e : letI := RestrictAction.right i B
         (paired i I).obj.postcompose H ≅ (paired i I').obj)
local notation "K" => ExtensionLift.underlying i I'
local notation "S" => paired i I'
variable (univ : letI := RestrictAction.right i B
    ∀ (D : Type u) [Category.{v} D] [Abelian D] [Linear k D],
      (relativeDeligneRestriction D k (paired i I)).IsEquivalence)
local notation "δ" => underlyingIso i I I' H e

omit [MonoidalLeftAction B P] [LinearModuleCategory B P k] in
include univ in
theorem ext {F G : N ⥤ P} (f : rightExactLinear k N P F) (g : rightExactLinear k N P G)
    {s t : F ⟶ G} (w : ∀ x, s.app ((pair B (J)).obj x) = t.app ((pair B (J)).obj x)) :
    s = t := by
  let := RestrictAction.right i B
  let T : RelativeDeligneTensorProduct.{v,u} (C := A) (M := B) (N := M) (P := N) k :=
    ⟨paired i I,univ⟩
  let : PreservesFiniteColimits F := f.1
  let : F.Linear k := f.2
  let : PreservesFiniteColimits G := g.1
  let : G.Linear k := g.2
  exact T.natTrans_ext (fun X m => w (X,m))

include univ e in
/-- If H intertwines two balanced action pairings, H has a compatible
B-module structure, with the specified comparison on all translates. -/
theorem linear (r : rightExactLinear k N P H) :
    ∃ _ : H.LeftLinear B, ∀ (X Y : B) (m : M),
      μₗ H X (Y ⊙ₗ (J).obj m) ≫ H.map (αₗ X Y ((J).obj m)).inv ≫ (δ).hom.app (X ⊗ Y,m) =
        X ⊴ₗ (δ).hom.app (Y,m) ≫ (αₗ X Y ((K).obj m)).inv := by
  let := RestrictAction.right i B
  let T : RelativeDeligneTensorProduct.{v,u} (C := A) (M := B) (N := M) (P := N) k :=
    ⟨paired i I,univ⟩
  have l (X : B) : rightExactLinear k N N (actionLeft N X) :=
    ⟨(actionLeft_exact X).2,inferInstance⟩
  have l' (X : B) : rightExactLinear k P P (actionLeft P X) :=
    ⟨(actionLeft_exact X).2,inferInstance⟩
  let U (X : B) : RightExactLinearFunctor k N P :=
    ⟨H ⋙ actionLeft P X,rightExactLinear_comp k P r (l' X)⟩
  let V₀ (X : B) : RightExactLinearFunctor k N P :=
    ⟨actionLeft N X ⋙ H,rightExactLinear_comp k P (l X) r⟩
  let t (X : B) : H ⋙ actionLeft P X ≅ actionLeft N X ⋙ H :=
    T.isoOfRestriction (U X) (V₀ X) (pairIso i I I' H e X)
  let F (m : M) := orbit (C := B) (J) m
  let V (m : M) := orbit (C := B) (K) m
  let a (m : M) : (F m).toFunctor ⋙ H ≅ (V m).toFunctor :=
    NatIso.ofComponents (fun X => (δ).app (X,m)) (by
      intro X Y f
      have q := (δ).hom.naturality (f ×ₘ 𝟙 m)
      simpa only [Functor.comp_map,FreeModulePresentation.pair,
        CategoryTheory.Functor.map_id,actionHom_id] using! q)
  have fac (m : M) (X Y : B) :
      (t X).hom.app ((F m).toFunctor.obj Y) ≫ H.map (μₗ (F m).toFunctor X Y) ≫
        (a m).hom.app (X ⊙ₗ Y) =
      X ⊴ₗ (a m).hom.app Y ≫ μₗ (V m).toFunctor X Y := by
    let D := relativeDeligneRestriction P k T.tensor
    let := T.universal P
    let z : D.obj (U X) ≅ D.obj (V₀ X) := ObjectProperty.isoMk _ (pairIso i I I' H e X)
    have w : (t X).hom.app ((F m).toFunctor.obj Y) =
        (pairIso i I I' H e X).hom.hom.app (Y,m) :=
      congrArg (fun u : D.obj (U X) ⟶ D.obj (V₀ X) => u.hom.hom.app (Y,m))
        (D.asEquivalence.fullyFaithfulFunctor.map_preimage z.hom)
    rw [w]
    exact ModuleFunctor.inducedLineator_app H (F m) (V m) (fun Y => (δ).app (Y,m)) X Y
  exact ⟨leftLinearOfGenerators (pair B (J)).obj (ext i I univ) H r l l' t
    (fun {_ _} f y => SliceLineator.naturality _ _ H (a y.2) t (fac y.2) f y.1)
    (fun A B y => SliceLineator.associativity _ _ H (a y.2) t (fac y.2) A B y.1)
    (fun y => SliceLineator.unit _ _ H (a y.2) t (fac y.2) y.1),fun X Y m => fac m X Y⟩

end CatLib.InducedModule
