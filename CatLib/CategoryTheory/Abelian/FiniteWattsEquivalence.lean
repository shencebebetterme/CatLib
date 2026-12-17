/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:42:17 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsEvaluation
public import CatLib.CategoryTheory.Abelian.BimoduleRepresentation
public import CatLib.CategoryTheory.Abelian.FiniteBimoduleHom

/-! # The equivalence on underlying categories in EGNO 2.5.4

The quasi-inverse of tensoring is evaluation at the regular module. To see that
every bimodule occurs, we take a left adjoint of its internal Hom functor and
compute its value at the regular module using the adjunction.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteEilenbergWatts
open CategoryTheory Limits
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
  [IsNoetherianRing A] (M : FiniteBimodule k A)

/-- The left adjoint to Hom(M,−), viewed as a right exact linear endofunctor. -/
def leftTensor : RightExactEnd k A :=
  ⟨M.homFunctor.leftAdjoint,
    inferInstanceAs (PreservesFiniteColimits M.homFunctor.leftAdjoint),
    linear_of_right_adjoint k (Adjunction.ofIsRightAdjoint M.homFunctor)⟩

/-- The canonical identification M ≅ M ⊗[A] A intertwines the right actions. -/
def leftTensorRegularIso : M ≅ (evaluation k A).obj (leftTensor M) :=
  FiniteBimodule.isoMk
    (coefficientIso (Adjunction.ofIsRightAdjoint M.homFunctor) M
      (fun Y => (M.regularHomEquiv Y).toEquiv) M.regularHomEquiv_naturality)
    (coefficientIso_comm (Adjunction.ofIsRightAdjoint M.homFunctor) M
      (fun Y => (M.regularHomEquiv Y).toEquiv) M.regularHomEquiv_naturality
      M.regularHomEquiv_balance)

variable (k A)

instance evaluation_essSurj : (evaluation k A).EssSurj where
  mem_essImage M := ⟨leftTensor M, ⟨(leftTensorRegularIso M).symm⟩⟩

instance evaluation_isEquivalence : (evaluation k A).IsEquivalence where

/-- Evaluation at A is the equivalence in the direction used by EGNO's proof. -/
def evaluationEquivalence : RightExactEnd k A ≌ FiniteBimodule k A :=
  (evaluation k A).asEquivalence

/-- Tensoring by a bimodule is the inverse equivalence. -/
abbrev tensorFunctor : FiniteBimodule k A ⥤ RightExactEnd k A :=
  (evaluationEquivalence k A).inverse

variable {k A}

/-- Bimodule identification of the coefficient, natural in M. -/
def coefficient : M ≅ (evaluation k A).obj ((tensorFunctor k A).obj M) :=
  ((evaluationEquivalence k A).counitIso.app M).symm

/-- The universal balanced map into the value of the tensor functor. -/
def tensorPresentation : Presentation ((tensorFunctor k A).obj M).obj := by
  let G := (tensorFunctor k A).obj M
  have : G.obj.Additive := rightExactEnd_additive k A G
  have : PreservesFiniteColimits G.obj := G.property.1
  let e := (FiniteBimodule.forget k A).mapIso (coefficient M)
  let act := M.action.toRingHom.comp (regularEnd A).symm.toRingHom
  apply (canonical G.obj).changeCoefficient e act
  intro a
  obtain ⟨r, rfl⟩ := (regularEnd A).surjective a
  change (M.action ((regularEnd A).symm (regularEnd A r))).asHom ≫ (coefficient M).hom.hom =
    (coefficient M).hom.hom ≫ G.obj.map (regularEnd A r).asHom
  rw [RingEquiv.symm_apply_apply]
  exact (coefficient M).hom.comm r

end CatLib.FiniteEilenbergWatts
