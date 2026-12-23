/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:43:56 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Evaluation
public import CatLib.TensorCategory.Module.InternalEnd

/-! # Multiplication on internal ends in the unit slice -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
open scoped MonoidalRightAction CategoryTheory.Prod
open Functor.LaxLeftLinear Functor.LeftLinear
variable (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)


open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option quotPrecheck false
variable {m : M} {H : A} (t : ModuleInternalHom A m m H)
local notation "S" => slice T
local notation "x" => (S).obj m
local notation "v" => evaluate i T lin t

omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
  [LinearModuleCategory A M k] [LinearModuleCategory B N k] [i.Additive] [IsTensorFunctor k i] in
theorem evaluate_one :
    (ε i ≫ i.map (identity t)) ⊵ₗ (x) ≫ (v) = (λₗ[B] (x)).hom := by
  let := RestrictAction.action i N
  let : (S).LeftLinear A := lin
  have h : η i ⊵ₗ (x) ≫ (λₗ[B] (x)).hom =
      (lineator i T lin (𝟙_ A) m).hom ≫ (S).map (λₗ[A] m).hom := μₗ_unitality (C:=A) (S) m
  rw [comp_actionHomLeft,Category.assoc,evaluate_natural,
    show actingHomEquiv t _ (identity t) = _ from t.homEquiv.apply_symm_apply (λₗ[A] m).hom,
    ← h,← Category.assoc,← comp_actionHomLeft,ε_η,id_actionHomLeft,Category.id_comp]

omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
  [LinearModuleCategory A M k] [LinearModuleCategory B N k] [i.Additive] [IsTensorFunctor k i] in
theorem evaluate_mul :
    (μ i H H ≫ i.map (composition t t t)) ⊵ₗ (x) ≫ (v) =
      (αₗ (i.obj H) (i.obj H) (x)).hom ≫ i.obj H ⊴ₗ (v) ≫ (v) := by
  let := RestrictAction.action i N
  let : (S).LeftLinear A := lin
  have a : (lineator i T lin (H ⊗ H) m).hom ≫ (S).map (αₗ H H m).hom =
      (δ i H H ⊵ₗ (x) ≫ (αₗ (i.obj H) (i.obj H) (x)).hom) ≫
        i.obj H ⊴ₗ (lineator i T lin H m).hom ≫ (lineator i T lin H (H ⊙ₗ m)).hom :=
    μₗ_associativity (S) H H m
  have n : i.obj H ⊴ₗ (S).map t.eval ≫ (lineator i T lin H m).hom =
      (lineator i T lin H (H ⊙ₗ m)).hom ≫ (S).map (H ⊴ₗ t.eval) :=
    μₗ_naturality_right (S) H t.eval
  rw [comp_actionHomLeft,Category.assoc,evaluate_natural,
    show actingHomEquiv t _ (composition t t t) = _ from
      t.homEquiv.apply_symm_apply ((αₗ H H m).hom ≫ H ⊴ₗ t.eval ≫ t.eval),
    Functor.map_comp,Functor.map_comp,← Category.assoc (lineator _ _ _ _ _).hom,a]
  unfold evaluate
  simp only [actionHomRight_comp,Category.assoc,← comp_actionHomLeft_assoc,μ_δ,
    id_actionHomLeft,Category.id_comp]
  rw [← Category.assoc (i.obj H ⊴ₗ (S).map t.eval),n,Category.assoc]

variable [i.Full] (h : Closed i T) {K : B}
  (b : ModuleInternalHom B ((slice T).obj m) ((slice T).obj m) K)

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] [LinearModuleCategory A M k] in
include h lin in
/-- The transported evaluation preserves the full algebra structure,
including the unit and the order of composition. -/
theorem slice_end : Nonempty (i.mapMon.obj (endAlgebra t) ≅ endAlgebra b) := by
  have ev {Y : B} (p : Y ⟶ K) : b.homEquiv p = p ⊵ₗ (x) ≫ b.eval := b.homEquiv_eq p
  let f := b.homEquiv.symm (v)
  have ef : f ⊵ₗ (x) ≫ b.eval = (v) :=
    (b.homEquiv_eq f).symm.trans (b.homEquiv.apply_symm_apply _)
  obtain ⟨g,eg⟩ := (evaluate_bijective i T lin t h K).surjective b.eval
  change g ⊵ₗ (x) ≫ (v) = b.eval at eg
  have fg : f ≫ g = 𝟙 _ := by
    apply (evaluate_bijective i T lin t h _).injective
    simp only [comp_actionHomLeft,Category.assoc,eg,ef,id_actionHomLeft,Category.id_comp]
  have gf : g ≫ f = 𝟙 _ := by
    apply b.homEquiv.injective
    rw [ev,ev,comp_actionHomLeft,Category.assoc,ef,eg,
      id_actionHomLeft,Category.id_comp]
  let e : i.obj H ≅ K := ⟨f,g,fg,gf⟩
  refine ⟨Mon.mkIso e ?_ ?_⟩
  · change (ε i ≫ i.map (identity t)) ≫ f = identity b
    apply b.homEquiv.injective
    rw [ev,ev,comp_actionHomLeft,Category.assoc,ef,evaluate_one,identity_eval]
  · change (μ i H H ≫ i.map (composition t t t)) ≫ f = (f ⊗ₘ f) ≫ composition b b b
    apply b.homEquiv.injective
    rw [ev,ev,comp_actionHomLeft,Category.assoc,ef,evaluate_mul,
      comp_actionHomLeft,Category.assoc,composition_eval,MonoidalCategory.tensorHom_def,comp_actionHomLeft,
      whiskerLeft_actionHomLeft,whiskerRight_actionHomLeft]
    simp only [Category.assoc,Iso.inv_hom_id_assoc,← actionHomRight_comp_assoc,ef]
    rw [← action_exchange_assoc,ef]

end RelativeSequence
end CatLib
