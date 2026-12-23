/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:04:49 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.RestrictionExact
public import CatLib.CategoryTheory.Abelian.DeligneGenerators

/-! # Constructing a Deligne product using a pair of free cyclic vectors -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Limits
open scoped TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u v w t r
variable {k : Type u} [Field k] {B : Type v} [Ring B] [Algebra k B]
    {P : FiniteModuleRep k B} {p : P.V} (hp : Function.Bijective (P.eval p))

/-- A free cyclic vector identifies the represented functor with the forgetful one. -/
def vectorEquiv (X : FiniteModuleRep k B) : (P ⟶ X) ≃ₗ[k] X.V where
  toFun a := a.hom.hom p
  invFun y := fromRegularEval hp y
  left_inv a := by
    apply hom_ext
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨b,rfl⟩ := hp.surjective x
    rw [fromRegularEval_apply]
    exact (a.comm b p).symm
  right_inv y := by
    have e := fromRegularEval_apply hp y 1
    simpa using e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hp in
theorem projective_of_bijective_eval : Projective P := by
  constructor
  intro X Y f g ep
  obtain ⟨x,hx⟩ := (ModuleCat.epi_iff_surjective _).mp ((forget k B).map_epi g)
    (vectorEquiv hp Y f)
  obtain ⟨a,rfl⟩ := (vectorEquiv hp X).surjective x
  exact ⟨a,(vectorEquiv hp Y).injective hx⟩

variable {C : Type w} [Ring C] [Algebra k C] {A : Type t} [Ring A] [Algebra k A]
    {Q : FiniteModuleRep k C} {q : Q.V} (hq : Function.Bijective (Q.eval q))
    (J : RightExactBilinearFunctor k (FiniteModuleRep k B) (FiniteModuleRep k C) (FiniteModuleRep k A))

/-- For multiplication on representations, the morphism comparison
on the two generators suffices, even when the associator is nontrivial. -/
def productOfGenerators [FiniteDimensional k B] [FiniteDimensional k C] [FiniteDimensional k A]
    (e : (J.obj.obj (P,Q)).V ≃ₗ[k] (P.V ⊗[k] Q.V))
    (he : Function.Bijective ((J.obj.obj (P,Q)).eval (e.symm (p ⊗ₜ[k] q))))
    (naturality : ∀ (a : P ⟶ P) (b : Q ⟶ Q),
      e ((J.obj.map (a,b)).hom.hom (e.symm (p ⊗ₜ[k] q))) =
        (a.hom.hom p) ⊗ₜ[k] (b.hom.hom q)) :
    DeligneTensorProduct.{u,r} k (FiniteModuleRep k B) (FiniteModuleRep k C) (FiniteModuleRep k A) where
  tensor := J
  universal E _ _ _ := by
    let := finiteAbelianOfLarge k B
    let := finiteAbelianOfLarge k C
    let := finiteAbelianOfLarge k A
    let := projective_of_bijective_eval hp
    let := projective_of_bijective_eval hq
    let := projective_of_bijective_eval he
    apply DeligneTensorProduct.universal_of_projective_generators J P Q
      (isSeparator_of_bijective_eval hp) (isSeparator_of_bijective_eval hq)
      (isSeparator_of_bijective_eval he) _ E
    let x := TensorProduct.congr (vectorEquiv hp P) (vectorEquiv hq Q)
    let y := (vectorEquiv he (J.obj.obj (P,Q))).trans e
    have eq : y.toLinearMap.comp (J.mapTensor P P Q Q) = x.toLinearMap := by
      refine TensorProduct.ext' fun a b => ?_
      rw [LinearMap.comp_apply,J.mapTensor_tmul]
      exact naturality a b
    have bij : Function.Bijective (y.toLinearMap.comp (J.mapTensor P P Q Q)) := eq.symm ▸ x.bijective
    exact ⟨fun _ _ h => bij.injective (congrArg y h),
      fun z => by obtain ⟨w,hw⟩ := bij.surjective (y z); exact ⟨w,y.injective hw⟩⟩

end CatLib.FiniteModuleRep
