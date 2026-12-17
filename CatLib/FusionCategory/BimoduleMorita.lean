/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:07:17 +08:00
-/
module

public import CatLib.FusionCategory.BimoduleFusion
public import CatLib.FusionCategory.Center.Morita
public import CatLib.FusionCategory.AlgebraModuleAction
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor

/-! # The Morita equivalence of an endobimodule category

The action on C_A implements the duality between C and its category of
A-bimodules. In particular their Drinfeld centers are braided equivalent.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  (A : Mon C) [Nonempty (SimpleClass (RightModules A.X))]
  (sep : IsSeparableAlgebraObject A.X) (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A.X))
local notation "Dual" => DualModuleCategory C (RightModules A.X) k
local notation "B" => Bimod A A

/-- Tensoring on the right by a bimodule is the Morita equivalence
Bimod(A,A)^rev ≃ Fun_C(C_A,C_A) with its coherent lineators. -/
def bimoduleMoritaDual :
    letI := bimoduleFusion k A sep irr
    MoritaDualEquivalence (C := C) (D := B) k (RightModules A.X) := by
  letI := DualModuleCategory.algebraModuleFusion k A sep irr
  letI := FusionCategory.reverseTensor (C := Dual) (k := k)
  let e := bimoduleDualReverseEquivalence k A
  letI := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  letI := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  letI := linearOfFullyFaithful k e.functor e.fullyFaithfulFunctor
  letI := linearFunctor_ofFullyFaithful k e.functor e.fullyFaithfulFunctor
  letI := bimoduleFusion k A sep irr
  let E := tensorByBimodule.bimoduleEquivalence k A A
  refine { equiv := reversedEquivalence E,
           monoidal := inferInstanceAs (reversedFunctor E.functor).Monoidal, linear := ?_ }
  intro X Y r f g m
  have h : e.functor.map (r • f + g) = r • e.functor.map f + e.functor.map g := by
    rw [e.functor.map_add, e.functor.map_smul]
  exact congrArg (fun t : e.functor.obj X ⟶ e.functor.obj Y => t.unmop.unmop.hom.hom.app m) h

/-- The common module category C_A induces a k-linear braided equivalence
Z(Bimod(A,A)) ≃ Z(C). -/
def bimoduleCenterEquivalence :
    letI := bimoduleFusion k A sep irr
    LinearBraidedEquivalence k (Center B) (Center C) := by
  letI := bimoduleFusion k A sep irr
  exact ((bimoduleMoritaDual k A sep irr).braidedCenterEquivalence (RightModules.exactAction_of_separable k A.X sep)).symm

end CatLib
