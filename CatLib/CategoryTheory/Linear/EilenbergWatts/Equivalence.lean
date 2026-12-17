/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 00:02:41 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.EilenbergWatts.Evaluation
public import CatLib.CategoryTheory.Abelian.TensorCoefficient
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Coseparator
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # The Eilenberg–Watts equivalence for unrestricted modules (EGNO 2.5.5)

The module-valued functor `Hom(M, −)` has a left adjoint whose value at
the regular module recovers `M` with both actions. This proves essential
surjectivity of evaluation. Transport of composition gives the monoidal
structure on central bimodules.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEilenbergWatts
open CategoryTheory Limits MonoidalCategory
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false
universe u

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace CentralBimodule
variable (M : CentralBimodule k A) {X Y : ModuleCat.{u} A}

/-- Apply the representable functor, then restrict its scalars via the right action. -/
def homFunctor : ModuleCat.{u} A ⥤ ModuleCat.{u} A :=
  preadditiveCoyonedaObj M.V ⋙ ModuleCat.restrictScalars
    ((RingHom.op M.action.toRingHom).comp (RingEquiv.opOp A).toRingHom)

instance homFunctor_linear : M.homFunctor.Linear k where
  map_smul {X Y} f t := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    let g : M.V ⟶ X := h
    change g ≫ (t • f) = (M.action (algebraMap k Aᵐᵒᵖ t)).asHom ≫ (g ≫ f)
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, End.smul_asHom,
      End.one_asHom, Linear.smul_comp, Category.id_comp, Linear.comp_smul]

instance homFunctor_isRightAdjoint : M.homFunctor.IsRightAdjoint := by
  have : PreservesLimits M.homFunctor := by
    let U := CategoryTheory.forget (ModuleCat.{u} A)
    have : PreservesLimits (M.homFunctor ⋙ U) :=
      inferInstanceAs (PreservesLimits (coyoneda.obj (Opposite.op M.V)))
    exact preservesLimits_of_reflects_of_preserves _ U
  exact isRightAdjoint_of_preservesLimits_of_isCoseparating.{u} (isCoseparator_coseparator _) _

end CentralBimodule

section EssentialSurjectivity
variable (M : CentralBimodule k A)

/-- Tensoring by M is the left adjoint to the module-valued Hom. -/
def leftTensor : RightExactEnd k A :=
  ⟨M.homFunctor.leftAdjoint,
    ⟨inferInstanceAs (PreservesFiniteColimits M.homFunctor.leftAdjoint),
      linear_of_right_adjoint k (Adjunction.ofIsRightAdjoint M.homFunctor)⟩,
    inferInstanceAs (PreservesFilteredColimits M.homFunctor.leftAdjoint)⟩

/-- Evaluation of the adjunction at the free rank-one module. -/
def adjointHom (Y : ModuleCat.{u} A) :
    ((leftTensor M).obj.obj (regular A) ⟶ Y) ≃ (M.V ⟶ Y) :=
  ((Adjunction.ofIsRightAdjoint M.homFunctor).homEquiv (regular A) Y).trans
    (elementEquiv (M.homFunctor.obj Y)).symm.toEquiv

theorem adjointHom_apply {Y : ModuleCat.{u} A} (f : (leftTensor M).obj.obj (regular A) ⟶ Y) :
    adjointHom M Y f = adjointHom M _ (𝟙 _) ≫ f := by
  let a := Adjunction.ofIsRightAdjoint M.homFunctor
  have e := a.homEquiv_naturality_right (X := regular A) (𝟙 _) f
  rw [Category.id_comp] at e
  exact congrArg (fun u => (elementEquiv (M.homFunctor.obj Y)).symm u) e

/-- Yoneda identifies M with its tensor product with the regular module. -/
def leftTensorRegularIso : M ≅ (evaluation k A).obj (leftTensor M) := by
  let i : M.V ≅ (leftTensor M).obj.obj (regular A) := {
    hom := adjointHom M _ (𝟙 _)
    inv := (adjointHom M _).symm (𝟙 _)
    hom_inv_id := by rw [← adjointHom_apply, Equiv.apply_symm_apply]
    inv_hom_id := by
      apply (adjointHom M _).injective
      rw [adjointHom_apply, ← Category.assoc, ← adjointHom_apply,
        Equiv.apply_symm_apply, Category.id_comp] }
  refine CentralBimodule.isoMk i ?_
  intro a
  let adj := Adjunction.ofIsRightAdjoint M.homFunctor
  change (M.action a).asHom ≫ adjointHom M _ (𝟙 _) =
    adjointHom M _ (𝟙 _) ≫ (leftTensor M).obj.map (regularEnd A a).asHom
  rw [← adjointHom_apply]
  let f := adj.homEquiv (regular A) _ (𝟙 _)
  have e := adj.homEquiv_naturality_left (regularEnd A a).asHom (𝟙 _)
  rw [Category.comp_id] at e
  refine Eq.trans ?_ (congrArg (fun u => (elementEquiv (M.homFunctor.obj _)).symm u) e).symm
  change (M.action a).asHom ≫ (show M.V ⟶ _ from f.hom 1) = f.hom (1 * a.unop)
  rw [one_mul]
  exact ((map_smul f.hom a.unop (1 : A)).symm.trans
    (congrArg f.hom (mul_one a.unop)))

variable (k A)

instance evaluation_essSurj : (evaluation k A).EssSurj where
  mem_essImage M := ⟨leftTensor M, ⟨(leftTensorRegularIso M).symm⟩⟩

instance evaluation_isEquivalence : (evaluation k A).IsEquivalence where

/-- Evaluation at A is the equivalence in the direction used by EGNO's proof. -/
def evaluationEquivalence : RightExactEnd k A ≌ CentralBimodule k A :=
  (evaluation k A).asEquivalence

/-- Tensoring by a bimodule is the inverse equivalence. -/
abbrev tensorFunctor : CentralBimodule k A ⥤ RightExactEnd k A :=
  (evaluationEquivalence k A).inverse

variable {k A}

/-- Bimodule identification of the coefficient, natural in M. -/
def coefficient : M ≅ (evaluation k A).obj ((tensorFunctor k A).obj M) :=
  ((evaluationEquivalence k A).counitIso.app M).symm

variable (k A)

instance tensorFunctor_linear : (tensorFunctor k A).Linear k := by
  let e := evaluationEquivalence k A
  have : e.functor.Linear k := inferInstanceAs ((evaluation k A).Linear k)
  exact inferInstanceAs (e.inverse.Linear k)

end EssentialSurjectivity

section Monoidal
variable (k A)
instance bimoduleMonoidalCategory : MonoidalCategory (CentralBimodule k A) :=
  Monoidal.transport (evaluationEquivalence k A)

/-- Tensoring and evaluation at A are quasi-inverse in this order. -/
abbrev monoidalEquivalence : CentralBimodule k A ≌ RightExactEnd k A :=
  (evaluationEquivalence k A).symm

instance tensorFunctor_monoidal : (tensorFunctor k A).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (evaluationEquivalence k A)).inverse.Monoidal

instance evaluation_monoidal : (evaluation k A).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (evaluationEquivalence k A)).functor.Monoidal

instance monoidalEquivalence_functor : (monoidalEquivalence k A).functor.Monoidal :=
  tensorFunctor_monoidal k A

instance monoidalEquivalence_inverse : (monoidalEquivalence k A).inverse.Monoidal :=
  evaluation_monoidal k A

/-- EGNO 2.5.5. The unit and counit are monoidal natural isomorphisms. -/
instance monoidalEquivalence_isMonoidal : (monoidalEquivalence k A).IsMonoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (evaluationEquivalence k A)).symm.IsMonoidal

theorem tensorUnit_V : (𝟙_ (CentralBimodule k A)).V = regular A := rfl

theorem tensorUnit_action (a : Aᵐᵒᵖ) :
    ((𝟙_ (CentralBimodule k A)).action a).asHom = (regularEnd A a).asHom := rfl

end Monoidal

/-- The Eilenberg–Watts equivalence is monoidal and linear in both directions. -/
theorem eilenbergWatts (K B : Type u) [Field K] [Ring B] [Algebra K B] :
    (monoidalEquivalence K B).IsMonoidal ∧ (tensorFunctor K B).Linear K ∧
      (evaluation K B).Linear K :=
  ⟨monoidalEquivalence_isMonoidal K B, tensorFunctor_linear K B, evaluation_linear K B⟩

end CatLib.ModuleEilenbergWatts
