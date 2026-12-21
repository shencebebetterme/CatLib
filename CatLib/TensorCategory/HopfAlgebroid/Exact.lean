/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:47:54 +08:00
-/
module

public import CatLib.TensorCategory.HopfAlgebroid.Finite
public import CatLib.HopfAlgebra.ModuleFiberExact

/-! # Forgetting both actions of a finite central bimodule -/
@[expose] public section
noncomputable section
namespace CatLib.HopfAlgebroid
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory Bimonad
universe u v
open scoped ModuleCat
open CategoryTheory.Functor
variable (k R : Type u) [Field k] [Ring R] [Algebra k R] [FiniteDimensional k R]
    [IsNoetherianRing R]
open FiniteEilenbergWatts ProjectiveEvaluation

theorem forget_exact :
    PreservesFiniteLimits (FiniteBimodule.forget k R) ∧
      PreservesFiniteColimits (FiniteBimodule.forget k R) := by
  let := finiteAbelian_fgModuleCat k R
  let := regular_projective R
  let E := evaluationEquivalence k R
  let G := ev k (FGModuleCat.{u} R) (regular R)
  have : G.IsRightAdjoint := (adj k (FGModuleCat.{u} R) (regular R)).isRightAdjoint
  have : PreservesFiniteColimits G := ev_colimits k (regular R)
  let i : E.inverse ⋙ G ≅ FiniteBimodule.forget k R :=
    isoWhiskerRight E.counitIso (FiniteBimodule.forget k R)
  exact ⟨preservesFiniteLimits_of_natIso i,preservesFiniteColimits_of_natIso i⟩

abbrev vector : FiniteBimodule k R ⥤ ModuleCat.{u} k :=
  FiniteBimodule.forget k R ⋙ moduleFiber k R

variable {C : Type v} [Category.{u} C] [FiniteTensorCategory k C]
    (U : C ⥤ FiniteBimodule k R) [U.Faithful] [U.Additive] [U.Linear k]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]

open MatrixCoefficient in
theorem algebra_model :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : FiniteDimensional k A)
      (E : C ≌ FGModuleCat.{u} A), E.functor.Linear k ∧
        Nonempty (E.functor ⋙ moduleFiber k A ≅ U ⋙ vector k R) := by
  obtain ⟨a,b⟩ := forget_exact k R
  let := FiniteAbelianCategory.essentiallySmall k C
  let F := U ⋙ vector k R
  have : ∀ X, FiniteDimensional k (F.obj X) :=
    fun X => moduleFiber_obj_finite k R (U.obj X).V
  let := hasCoend F
  have := coend_finiteDimensional F
  let A := WithConv (Coend F →ₗ[k] k)
  let E := dualModuleEquivalence F
  have : FiniteDimensional k A :=
    FiniteDimensional.of_injective (WithConv.linearEquiv k (Coend F →ₗ[k] k)).toLinearMap
      (WithConv.linearEquiv k (Coend F →ₗ[k] k)).injective
  let i (X : C) : (moduleFiber k A).obj (E.functor.obj X) ≅ F.obj X := by
    let := (coaction F X).dualModule
    let := (coaction F X).dualModule_tower
    let t : (E.functor.obj X).obj ≃ₗ[A] F.obj X := LinearEquiv.refl _ _
    exact (t.restrictScalars k).toModuleIso
  refine ⟨A,inferInstance,inferInstance,inferInstance,E,?_,⟨NatIso.ofComponents i ?_⟩⟩
  exact inferInstanceAs (((comparison F) ⋙
    (FiniteRightComodule.dualEquivalence k (Coend F)).functor).Linear k)
  intro X Y f
  exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

end CatLib.HopfAlgebroid
