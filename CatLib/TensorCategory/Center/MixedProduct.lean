/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:18:12 +08:00
-/
module

public import CatLib.TensorCategory.Center.MixedHom
public import CatLib.TensorCategory.Center.MixedOuter
public import CatLib.TensorCategory.Module.EvaluationsPrecomposition
public import CatLib.TensorCategory.Module.MoritaOrbit

/-! # Relative Deligne products represented by mixed evaluation -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaModule
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open DualModuleCategory RightExactModuleFunctor
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

universe u v w
variable {k : Type*} [Field k] {C D E : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [FiniteTensorCategory k E]
    (M : MoritaModule k C D) (P : MoritaModule k C E)
local notation "A" => (DualModuleCategory C M.carrier k)ᴹᵒᵖ
local notation "J" => M.dual.reverseEquivalence.functor
attribute [local instance] RightExactModuleFunctor.abelian
attribute [local instance] preAction preLinear postAction mixedAction actionLeft_preservesFiniteColimits
local notation "H" => RightExactModuleFunctor C M.carrier P.carrier k
open Functor.LaxLeftLinear Functor.LaxRightLinear

open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction ModuleFunctor.toRightLinear

/-- One value of the evaluation functor is already a separator. A faithful
module functor back to the source has a left adjoint which carries the
source separator to a separator. Right exactness then gives the claim
for any separator of the mixed category. -/
theorem eval_separator {p : M.carrier} (sp : IsSeparator p)
    {q : H} (sq : IsSeparator q) : IsSeparator (q.obj.toFunctor.obj p) := by
  obtain ⟨A',ha⟩ := exists_faithful_module_functor k P.carrier M.dual.faithful
  let B := leftAdjointData A' P.exactAction
  have sb := sp.leftAdjoint_obj B.2.adj
  let := RightExactModuleFunctor.finiteAbelian k C M.carrier P.carrier
  let F := evaluation k C P.carrier p
  let : PreservesFiniteColimits F := evaluation_rightExact k p
  apply (Preadditive.isSeparator_iff _).mpr
  intro X Y f hf
  apply (Preadditive.isSeparator_iff _).mp sb f
  intro g
  let b := Module.finBasis k (q ⟶ B.1)
  have : Epi (biproduct.desc b) := FiniteRightAdjoint.epi_basisDesc k q B.1 sq
  apply (cancel_epi (F.map (biproduct.desc b))).mp
  apply FiniteRightAdjoint.mapBiproduct_ext F (fun _ : Fin (Module.finrank k (q ⟶ B.1)) => q)
  intro i
  rw [comp_zero,comp_zero, ← Category.assoc, ← Category.assoc]
  exact hf _

/-- Every C–E representative is the relative product of M with its
mixed functor category, in any equivalent D–E presentation. -/
def mixedProduct (N : MoritaModule k D E)
    (G : BimoduleCategoryEquivalence D E N.carrier (H)) :
    BimoduleTensorProduct.{v,w} k C D E M.carrier N.carrier P.carrier := by
  let I := BimoduleFunctor.id C D M.carrier
  let F := I.asRight.toFunctor
  let U := G.functor.toFunctor
  let : F.IsEquivalence := inferInstanceAs (𝟭 M.carrier).IsEquivalence
  let : U.IsEquivalence := G.toEquivalence.isEquivalence_functor
  have hF : rightExactLinear k M.carrier M.carrier F :=
    ⟨inferInstanceAs (PreservesFiniteColimits F), inferInstanceAs ((𝟭 M.carrier).Linear k)⟩
  have hU : rightExactLinear k N.carrier (H) U :=
    ⟨inferInstanceAs (PreservesFiniteColimits U), ModuleFunctor.linearOfAction k G.functor.toModuleFunctor⟩
  let B := (BalancedBifunctor.restrictInputs k I.asRight G.functor.toModuleFunctor hF hU).obj
    (M.evaluatedRex P)
  let ev : B.obj.Evaluations := (M.mixedEvaluations P).precompose I.asRight.toFunctor G.functor.toFunctor
  let p := (FiniteAbelianCategory.exists_projective_separator (C := M.carrier) k).choose
  let q := (FiniteAbelianCategory.exists_projective_separator (C := N.carrier) k).choose
  have hp : Projective p ∧ IsSeparator p := (FiniteAbelianCategory.exists_projective_separator k).choose_spec
  have hq : Projective q ∧ IsSeparator q := (FiniteAbelianCategory.exists_projective_separator k).choose_spec
  letI := hp.1
  letI := hq.1
  let s := B.obj.toFunctor.obj (p,q)
  have hs : IsSeparator s := M.eval_separator P hp.2 (hq.2.of_equivalence G.toEquivalence)
  letI : Projective s := (moduleFunctor_preservesProjectives k P.exactAction (U.obj q).obj).projective_obj hp.1
  have gp : GeneratesByFiniteSums p := fun X => ⟨_,_,FiniteRightAdjoint.epi_basisDesc k p X hp.2⟩
  have gq : GeneratesByFiniteSums q := fun X => ⟨_,_,FiniteRightAdjoint.epi_basisDesc k q X hq.2⟩
  have gs : GeneratesByFiniteSums s := fun X => ⟨_,_,FiniteRightAdjoint.epi_basisDesc k s X hs⟩
  exact {
    toRelativeDeligneTensorProduct := BalancedBifunctor.Evaluations.ofGenerators (R := B) gp gq gs ev
    outer := (M.evalOuter P).precompose I G.functor }

end CatLib.MoritaModule
