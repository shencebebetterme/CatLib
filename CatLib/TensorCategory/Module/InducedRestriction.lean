/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:38:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.InducedUnit
public import CatLib.TensorCategory.Module.InducedTransformation

/-! # Restriction from an induced module category -/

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
local notation "F₀" => RightExactModuleFunctor B N P k
variable (univ : letI := RestrictAction.right i B
    ∀ (D : Type u) [Category.{v} D] [Abelian D] [Linear k D],
      (relativeDeligneRestriction D k (paired i I)).IsEquivalence)
local notation "R₀" => restriction i I (P := P)

include univ in
theorem equivariant {F G : N ⥤ P} [F.LeftLinear B] [G.LeftLinear B]
    (η : (J) ⋙ F ⟶ (J) ⋙ G) (t : F ⟶ G)
    (w : ∀ (X : B) (m : M), μₗ F X ((J).obj m) ≫ t.app (X ⊙ₗ (J).obj m) =
      X ⊴ₗ η.app m ≫ μₗ G X ((J).obj m))
    (rF : rightExactLinear k N P F) (rG : rightExactLinear k N P G) :
    IsModuleNatTrans B t := by
  have l (X : B) : rightExactLinear k N N (actionLeft N X) :=
    ⟨(actionLeft_exact X).2,inferInstance⟩
  have l' (X : B) : rightExactLinear k P P (actionLeft P X) :=
    ⟨(actionLeft_exact X).2,inferInstance⟩
  intro X n
  let a : F ⋙ actionLeft P X ⟶ actionLeft N X ⋙ G := {
    app q := μₗ F X q ≫ t.app (X ⊙ₗ q)
    naturality := by
      intro q r f
      change X ⊴ₗ F.map f ≫ _ = _ ≫ G.map (X ⊴ₗ f)
      rw [μₗ_naturality_right_assoc,Category.assoc,t.naturality] }
  let b : F ⋙ actionLeft P X ⟶ actionLeft N X ⋙ G := {
    app q := X ⊴ₗ t.app q ≫ μₗ G X q
    naturality := by
      intro q r f
      change X ⊴ₗ F.map f ≫ _ = _ ≫ G.map (X ⊴ₗ f)
      rw [← Category.assoc,← actionHomRight_comp,t.naturality,actionHomRight_comp,
        Category.assoc,μₗ_naturality_right,Category.assoc] }
  exact NatTrans.congr_app (ext i I univ (rightExactLinear_comp k P rF (l' X))
    (rightExactLinear_comp k P (l X) rG) (s := a) (t := b)
    (fun p => atPair η t w X p.1 p.2)) n


include univ in
theorem full :
    letI := RestrictAction.action i P
    (R₀).Full := by
  let := RestrictAction.action i P
  let := RestrictAction.right i B
  constructor
  intro F G f
  let η : (J) ⋙ F.obj.toFunctor ⟶ (J) ⋙ G.obj.toFunctor := f.hom.hom
  let D := relativeDeligneRestriction P k (R)
  let := univ P
  let U : RightExactLinearFunctor k N P := ⟨_,F.property⟩
  let V : RightExactLinearFunctor k N P := ⟨_,G.property⟩
  let p : D.obj U ⟶ D.obj V := ObjectProperty.homMk (spreadBalanced i I f)
  let t : F.obj.toFunctor ⟶ G.obj.toFunctor := (D.preimage p).hom
  have w (X : B) (m : M) :
      μₗ F.obj.toFunctor X ((J).obj m) ≫ t.app (X ⊙ₗ (J).obj m) =
        X ⊴ₗ η.app m ≫ μₗ G.obj.toFunctor X ((J).obj m) := by
    have a : t.app (X ⊙ₗ (J).obj m) = (spreadBalanced i I f).hom.app (X,m) :=
      congrArg (fun u : D.obj U ⟶ D.obj V => u.hom.hom.app (X,m)) (D.map_preimage p)
    rw [a]
    exact spread_app i I f X m
  refine ⟨ObjectProperty.homMk ⟨t,equivariant i I univ η t w F.property G.property⟩,?_⟩
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  exact atSlice η t w m

omit [LinearModuleCategory B P k] in
include univ in
theorem faithful :
    letI := RestrictAction.action i P
    (R₀).Faithful := by
  let := RestrictAction.action i P
  constructor
  intro F G f g w
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  apply ext i I univ F.property G.property
  rintro ⟨X,m⟩
  apply (cancel_epi (μₗ F.obj.toFunctor X ((J).obj m))).mp
  have a : f.hom.hom.app ((J).obj m) = g.hom.hom.app ((J).obj m) :=
    congrArg (fun z => z.hom.hom.app m) w
  exact (f.hom.comm X ((J).obj m)).trans (by rw [a]; exact (g.hom.comm X ((J).obj m)).symm)

include univ in
theorem essSurj :
    letI := RestrictAction.action i P
    (R₀).EssSurj := by
  let := RestrictAction.action i P
  let := RestrictAction.right i B
  constructor
  intro G
  let T : RelativeDeligneTensorProduct.{v,u} (C := A) (M := B) (N := M) (P := N) k :=
    ⟨paired i I,univ⟩
  let H := T.lift (paired i G)
  let e := T.liftIso (paired i G)
  obtain ⟨lin,fac⟩ := linear i I G H.obj e univ H.property
  let F : F₀ := ⟨{ toFunctor := H.obj, linear := lin },H.property⟩
  let z : ((R₀).obj F).obj.toFunctor ≅ G.obj.toFunctor := atUnit i I G H.obj e
  have l : IsModuleNatTrans A z.hom := atUnit_linear i I G H.obj e fac
  exact ⟨F,⟨ObjectProperty.isoMk _ (ModuleFunctor.isoMk z l
    (IsModuleNatTrans.inv (C := A) z l))⟩⟩

include univ in
/-- Universal property of B ⊠_A M for module functors with target P.
Evaluation on I identifies the B-module functors with A-module
functors from M, with their equivariant transformations. -/
theorem equivalence :
    letI := RestrictAction.action i P
    (R₀).IsEquivalence := by
  let := RestrictAction.action i P
  exact { faithful := faithful i I univ, full := full i I univ,
          essSurj := essSurj i I univ }

end CatLib.InducedModule
