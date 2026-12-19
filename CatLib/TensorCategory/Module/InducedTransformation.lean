/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:37:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.InducedPairIso
public import CatLib.TensorCategory.Module.FreeTransformation
public import CatLib.TensorCategory.Module.BalancedSlices

/-! # Extension of equivariant transformations over the balanced product -/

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

/-- Restriction to the generating A-module functor. -/
def restriction :
    letI := RestrictAction.action i P
    (F₀) ⥤ RightExactModuleFunctor A M P k := by
  letI := RestrictAction.action i P
  letI := RestrictAction.action i N
  exact RestrictAction.restrictionExact i N P k ⋙ RightExactModuleFunctor.precompose P I

local notation "R₀" => restriction i I (P := P)

def pairingIso (F : F₀) :
    letI := RestrictAction.right i B
    letI := RestrictAction.action i P
    (paired i ((R₀).obj F)).obj ≅ (R).obj.postcompose F.obj.toFunctor := by
  letI := RestrictAction.right i B
  letI := RestrictAction.action i P
  let H := F.obj.toFunctor
  let w : FreeModulePresentation.pair B ((J) ⋙ H) ≅ FreeModulePresentation.pair B (J) ⋙ H :=
    NatIso.ofComponents (fun p => μₗIso H p.1 ((J).obj p.2)) (by
      rintro ⟨X,m⟩ ⟨Y,n⟩ ⟨f,g⟩
      exact (line_map (I := J) f g H).symm)
  refine BalancedBifunctor.isoMk w ?_
  intro X a m
  rw [balance]
  change ((αₗ X (i.obj a) (H.obj ((J).obj m))).hom ≫
      X ⊴ₗ (μₗ H (i.obj a) ((J).obj m) ≫ H.map (constraint i I a m).hom)) ≫
        μₗ H X ((J).obj (a ⊙ₗ m)) =
    μₗ H (X ⊗ i.obj a) ((J).obj m) ≫ H.map ((R).obj.balance X a m).hom
  rw [balance,H.map_comp,μₗ_associativity_assoc,actionHomRight_comp,Category.assoc,Category.assoc,
    μₗ_naturality_right]

def spreadBalanced {F G : F₀}
    (η : letI := RestrictAction.action i P; (R₀).obj F ⟶ (R₀).obj G) :
    letI := RestrictAction.right i B
    (R).obj.postcompose F.obj.toFunctor ⟶ (R).obj.postcompose G.obj.toFunctor := by
  letI := RestrictAction.right i B
  letI := RestrictAction.action i P
  exact (pairingIso i I F).inv ≫
    ((BalancedBifunctor.leftAction B P).changeBase i).pullLeftMap η.hom ≫ (pairingIso i I G).hom

theorem spread_app {F G : F₀}
    (η : letI := RestrictAction.action i P; (R₀).obj F ⟶ (R₀).obj G) (X : B) (m : M) :
    letI := RestrictAction.right i B
    letI := RestrictAction.action i P
    μₗ F.obj.toFunctor X ((J).obj m) ≫ (spreadBalanced i I η).hom.app (X,m) =
      X ⊴ₗ η.hom.hom.app m ≫ μₗ G.obj.toFunctor X ((J).obj m) := by
  let := RestrictAction.right i B
  let := RestrictAction.action i P
  change μₗ F.obj.toFunctor X ((J).obj m) ≫ δₗ F.obj.toFunctor X ((J).obj m) ≫
    (𝟙 X ⊙ₗₘ η.hom.hom.app m) ≫ μₗ G.obj.toFunctor X ((J).obj m) = _
  rw [μₗ_comp_δₗ_assoc,id_actionHom]

end CatLib.InducedModule
