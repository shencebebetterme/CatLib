/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:20:33 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.PointedColimit
public import CatLib.HopfAlgebra.CoendExact
public import CatLib.HopfAlgebra.CoendInvariant
public import CatLib.HopfAlgebra.CoendLifting

/-! # Reconstruction of an abelian category from its fiber functor

EGNO 1.10.1, with k-linearity as in the authors' corrections. We work with the
filtered presentation of the ind-object in the proof. Its realization in vector
spaces is the coend. The finite witness for a vanishing coefficient makes it
possible to lift subobjects without first constructing a cotensor functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits finiteRational
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{u} k)
  [∀ X, FiniteDimensional k (F.obj X)]

section
variable [HasCoend (bifunctor F)]

/-- The action of ground-field scalars via the dual algebra is the original action. -/
theorem comparison_smul (X : C) (t : k) (x : F.obj X) :
    t • (show ((comparison F).obj X).obj from x) = (show F.obj X from t • x) := by
  change contract (F.obj X) (algebraMap k (WithConv (Coend F →ₗ[k] k)) t).ofConv
    (coact F X x) = t • x
  rw [Algebra.algebraMap_eq_smul_one]
  change contract (F.obj X) (t • evaluate F 1) (coact F X x) = t • x
  rw [contract_smul, contract_evaluate]
  rfl

instance comparison_linear [Preadditive C] [Linear k C] [F.Linear k] :
    (comparison F).Linear k where
  map_smul {X Y} f t := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := congrArg (fun p : F.obj X ⟶ F.obj Y => p.hom x) (F.map_smul t f)
    exact h.trans (comparison_smul F Y t ((F.map f).hom x)).symm

end

variable [Abelian C] [Linear k C] [F.Additive] [F.Linear k] [F.Faithful]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [EssentiallySmall.{u} C]

/-- Every subobject lifts, so dominance upgrades to an equivalence. -/
theorem comparison_isEquivalence [HasCoend (bifunctor F)] : (comparison F).IsEquivalence := by
  have := hasPointedColimit F
  have := preservesPointedColimit F
  exact isEquivalence_of_dominant_of_liftsSubobjects (comparison F) (comparison_dominant F)
    (comparison_liftsSubobjects F (image_of_invariant F))

/-- EGNO 1.10.1. No existence of a coend, local finiteness or projective objects
is required as input. The equivalence is induced by the given functor F. -/
theorem reconstruction :
    letI := hasCoend F
    LocallyFinite k C ∧ (comparison F).IsEquivalence := by
  let := hasCoend F
  exact ⟨LocallyFinite.of_faithful_exact k (comparison F), comparison_isEquivalence F⟩

/-- The equivalence of EGNO 1.10.1, including a chosen inverse. -/
def equivalence :
    letI := hasCoend F
    C ≌ FiniteRightComodule k (Coend F) := by
  let := hasCoend F
  have := comparison_isEquivalence F
  exact (comparison F).asEquivalence

end CatLib.MatrixCoefficient
