/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:32:36 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Central
public import CatLib.CategoryTheory.Monoidal.RelativeCenterLinear

/-! # The relative center of the fiber functor as finite left comodules

A finite left comodule is represented as a finite right comodule of
the coopposite. Its left action is therefore by the opposite of the
usual convolution product, as in FGS Lemma 5.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra
local notation "U" => forgetFinite k H
local notation "L" => regular k H
open FiniteRightComodule
local notation "M" => FiniteRightComodule k (Coopposite H)
local notation "Z" => RelativeCenter (forgetFinite k H)

/-- The functor from finite left comodules sends the coaction to the crossing. -/
def toCenter : M ⥤ Z where
  obj := central k H
  map {V W} f := ⟨FGModuleCat.ofHom (linear f), (comm_iff k H _).mpr (by
    intro v
    exact (congrArg ((linear f).lTensor H) (coefficient_central k H V v)).trans
      ((map_leftCoact f v).trans (coefficient_central k H W _).symm))⟩
  map_id V := RelativeCenter.Hom.ext rfl
  map_comp f g := RelativeCenter.Hom.ext rfl

instance : (toCenter k H).Faithful where
  map_injective h := FiniteRightComodule.hom_ext (fun v =>
    congrArg (fun f => f.f.hom.hom v) h)

instance : (toCenter k H).Full where
  map_surjective {V W} g := by
    have h := (comm_iff k H g.f).mp g.comm
    refine ⟨leftHomMk g.f.hom.hom (fun v => ?_), RelativeCenter.Hom.ext rfl⟩
    exact (congrArg (g.f.hom.hom.lTensor H) (coefficient_central k H V v).symm).trans
      ((h v).trans (coefficient_central k H W _))

instance : (toCenter k H).Additive where
  map_add := by intros; exact RelativeCenter.Hom.ext rfl

instance : (toCenter k H).Linear k where
  map_smul _ _ := RelativeCenter.Hom.ext rfl

/-- The finite comodule corresponding to a relative central object. -/
def fromCentral (A : RelativeCenter (forgetFinite k H)) : M :=
  (coaction k H A).toCoopposite.toFiniteRightComodule

/-- Reconstruction gives back the original object over the original space. -/
def recover (A : RelativeCenter (forgetFinite k H)) :
    (toCenter k H).obj (fromCentral k H A) ≅ A :=
  RelativeCenter.isoMk
    (InducedCategory.isoMk (coaction k H A).toCoopposite.underlyingEquiv.toModuleIso)
    ((comm_iff k H _).mpr (by
      intro v
      exact (congrArg ((coaction k H A).toCoopposite.underlyingEquiv.toLinearMap.lTensor H)
        (coefficient_central k H (fromCentral k H A) v)).trans
          ((coaction k H A).underlyingEquiv_leftCoact v)))

instance : (toCenter k H).EssSurj where
  mem_essImage A := ⟨fromCentral k H A, ⟨recover k H A⟩⟩

instance : (toCenter k H).IsEquivalence where

/-- The equivalence of linear categories in FGS Lemma 5.1(1). -/
def equivalence : M ≌ Z := (toCenter k H).asEquivalence

end CatLib.DavydovYetter.Hopf
