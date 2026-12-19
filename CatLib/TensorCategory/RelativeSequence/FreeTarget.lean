/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:18:09 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.CanonicalTranslations
public import CatLib.TensorCategory.Module.FreeEquivalence
public import CatLib.CategoryTheory.Abelian.DeligneTransport

/-! # The endofunctor target via restriction to the unit slice -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open DeligneTensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {C M : Type*} {N : Type (max (v+1) l)}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
local notation "J" => T.tensor.obj
local notation "U" => 𝟙_ C

open MonoidalOpposite FreeModulePresentation

theorem regular_rex (n : N) : rightExactLinear k C N ((act T).flip.obj n) := by
  apply T.liftParam_rex_flip (pure T) (bil T)
  rintro ⟨Y,m⟩
  exact rightExactLinear_of_iso (rightExactLinear_comp k N (MultiringCategory.tensorLeft_rex k Y)
    (T.tensor.property.1 m)) (Iso.refl _)

local instance reverseAbelian {A : Type*} [Category* A] [Abelian A] : Abelian Aᴹᵒᵖ := by
  let e := unmopEquiv A
  let : HasFiniteProducts Aᴹᵒᵖ := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact abelianOfEquivalence e.functor

theorem orbit_rex (n : N) :
    letI := rightAction T
    rightExactLinear k Cᴹᵒᵖ N (actionRight Cᴹᵒᵖ n) := by
  let := rightAction T
  exact rightExactLinear_comp k N (F := (unmopEquiv C).functor)
    ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstanceAs ((unmopFunctor C).Linear k)⟩
    (regular_rex T n)

theorem free :
    letI := rightAction T
    IsFree.{v,max (v+1) l} k Cᴹᵒᵖ (slice T) := by
  let := rightAction T
  let := (inferInstanceAs ((unmopFunctor C).Linear k) : (unmopEquiv C).functor.Linear k)
  let : (CategoryTheory.Equivalence.refl : M ≌ M).functor.Linear k :=
    inferInstanceAs ((𝟭 M).Linear k)
  let D := T.ofEquivalences (unmopEquiv C) (CategoryTheory.Equivalence.refl : M ≌ M)
  refine ⟨D,⟨(NatIso.ofComponents
    (F := FreeModulePresentation.pair Cᴹᵒᵖ (slice T)) (G := D.tensor.obj)
    (fun p => sliceComp T p.1.unmop p.2) ?_).symm⟩⟩
  rintro ⟨X,m⟩ ⟨Y,n⟩ ⟨f,g⟩
  have a :
      (f ⊵ₗ (slice T).obj m) ≫ (sliceComp T Y.unmop m).hom =
        (sliceComp T X.unmop m).hom ≫ (J).map (f.unmop ×ₘ 𝟙 m) :=
    NatTrans.congr_app ((sliceIso T).hom.naturality f.unmop) m
  have b : Y ⊴ₗ (slice T).map g ≫ (sliceComp T Y.unmop n).hom =
      (sliceComp T Y.unmop m).hom ≫ (J).map (𝟙 Y.unmop ×ₘ g) :=
    ((sliceIso T).hom.app Y.unmop).naturality g
  change (f ⊙ₗₘ (slice T).map g) ≫ (sliceComp T Y.unmop n).hom =
    (sliceComp T X.unmop m).hom ≫ (J).map (f.unmop ×ₘ g)
  rw [actionHom_def,Category.assoc,b,← Category.assoc,a,Category.assoc,← (J).map_comp]
  simp

/-- The target of the relative sequence, in the endofunctor model,
is equivalent by restriction to the right exact functors M → C ⊠ M. -/
def restriction :
    letI := rightAction T
    DualModuleCategory Cᴹᵒᵖ N k ⥤ RightExactLinearFunctor k M N := by
  letI := rightAction T
  exact (unmopEquiv _).functor ⋙ (free T).restrict

instance restriction_equivalence : (restriction T).IsEquivalence := by
  let := rightAction T
  have l (X : Cᴹᵒᵖ) : rightExactLinear k N N (actionLeft N X) := rex T X.unmop
  let := (free T).equivalence l l (orbit_rex T)
  unfold restriction
  infer_instance

end CatLib.RelativeSequence.ExteriorRight
