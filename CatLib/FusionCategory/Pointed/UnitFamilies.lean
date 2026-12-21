/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:09:28 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.SubgroupMultiplicity
public import CatLib.Models.GradedVec.Twist.CentralUnit

/-! # Detecting the tensor unit inside the subgroup intertwiner space -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator.SubgroupMaps
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec TwistedGradedVec.SubgroupDatum
open scoped Classical
open FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
universe u
variable {G k : Type u} [Group G] [Field k] [Fintype G] {ω : G → G → G → kˣ}
    {h : IsAssociatorCocycle ω} (n : IsNormalizedAssociator ω) (P : SubgroupDatum h)
    (X : Center (TwistedGradedVec ω h))
local notation "R" => Bimod.regular P.alg
local notation "I" => 𝟙_ (Center (TwistedGradedVec ω h))
set_option quotPrecheck false in
local notation "V" => X.1.obj.obj ⟨1⟩
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

theorem regular_scalar (a x : P.H) (p : a.val*x.val=x.val*a.val) (v : fiber (R) a.val) :
    transport (R) x p v = ((P.ψ a x / P.ψ x a : kˣ) : k) • v := by
  apply (left_injective (R) x p.symm)
  change left (R) x p.symm (transport (R) x p v) = left (R) x p.symm _
  rw [left_transport,left_smul]
  funext i
  have e := SubgroupAlgebra.multiplication_apply P.H (Set.toFinite _) P.ψ
    x.property a.property p.symm (P.basis x) v i
  have d := SubgroupAlgebra.multiplication_apply P.H (Set.toFinite _) P.ψ
    a.property x.property rfl v (P.basis x) i
  exact d.trans (by
    change _ = ((P.ψ a x / P.ψ x a : kˣ) : k) * _
    rw [show left (R) x p.symm v i = _ from e]
    change (P.ψ a x : k) * v ⟨a.property⟩ * 1 =
      ((P.ψ a x / P.ψ x a : kˣ) : k) * ((P.ψ x a : k) * 1 * v ⟨a.property⟩)
    rw [mul_one,mul_one,← mul_assoc,← Units.val_mul,div_mul_cancel])

include n in
theorem regular_one (x : P.H) (p : 1*x.val=x.val*1) (v : fiber (R) 1) :
    transport (R) x p v = v := by
  have e : P.ψ 1 x = P.ψ x 1 := by
    apply mul_left_cancel (a := (P.ψ 1 1)⁻¹)
    rw [P.law.left_unit,P.law.right_unit,n.left,n.middle,inv_one]
  refine (regular_scalar P 1 x p v).trans ?_
  simp [e]

def UnitLike (f : Maps X (R)) : Prop :=
  (∀ a, a ≠ 1 → ∀ v, f a v = 0) ∧
  ∀ (x : G) (p : 1*x=x*1) v, f 1 (centralTransport X x p v) = f 1 v

include n in
theorem UnitLike.fixed {f : Maps X (R)} (hf : UnitLike P X f) (x : P.H) : act X (R) x f = f := by
  funext a
  apply LinearMap.ext
  intro v
  by_cases ha : a = 1
  · subst a
    have p : 1*x.val=x.val*1 := by simp
    exact (regular_one n P x p _).symm.trans ((act_apply X (R) f x p v).trans (hf.2 _ p v))
  · let b := rightConjugation x.val a
    have p : a*x.val=x.val*b := ConjugationAction.target_eq _ _
    have hb : b ≠ 1 := fun e => ha (mul_right_cancel (p.trans (by rw [e];simp)))
    apply (transport (R) x p).injective
    rw [act_apply,hf.1 b hb,hf.1 a ha,map_zero]

def unitFiber : (I).1.obj.obj ⟨1⟩ ≃ₗ[k] fiber (R) 1 :=
  (unitFiberIso (k := k) (rfl : (1 : G) = 1)).toLinearEquiv.trans
    { toFun := fun c => c • P.basis 1
      invFun := fun v => v ⟨P.H.one_mem⟩
      left_inv := fun c => mul_one c
      right_inv := fun v => (SubgroupAlgebra.eq_smul_basisVector P.H (Set.toFinite _) 1 v).symm
      map_add' := fun c d => add_smul c d _
      map_smul' := fun c d => mul_smul c d _ }

def unitComponents : (X ⟶ I) →ₗ[k] Maps X (R) where
  toFun g := Pi.single 1 ((unitFiber P).toLinearMap ∘ₗ (g.f.hom.app ⟨1⟩).hom)
  map_add' g g' := by
    rw [← Pi.single_add]
    exact congrArg (Pi.single 1) (LinearMap.ext fun v => map_add (unitFiber P) _ _)
  map_smul' c g := by
    rw [RingHom.id_apply,← Pi.single_smul]
    exact congrArg (Pi.single 1) (LinearMap.ext fun v => map_smul (unitFiber P) c _)

theorem unitComponents_one (g : X ⟶ I) (v : V) :
    unitComponents P X g 1 v = unitFiber P (g.f.hom.app ⟨1⟩ v) := by
  simp only [unitComponents,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_eq_same]
  rfl

theorem unitComponents_injective : Function.Injective (unitComponents P X) := by
  intro f g e
  apply Center.ext
  apply ObjectProperty.hom_ext (IsFinite k G)
  apply NatTrans.ext
  funext ⟨a⟩
  apply ConcreteCategory.hom_ext
  intro v
  by_cases ha : a = 1
  · subst a
    apply (unitFiber P).injective
    rw [← unitComponents_one,← unitComponents_one,e]
  · exact (ModuleCat.isZero_iff_subsingleton.mp (convolutionUnit_isZero k G a ha)).elim _ _

include n in
theorem unit_range (f : Maps X (R)) :
    f ∈ LinearMap.range (unitComponents P X) ↔ UnitLike P X f := by
  have fixed (x : G) (p : 1*x=x*1) (v : (I).1.obj.obj ⟨1⟩) :
      centralTransport (I) x p v = v := by
    obtain ⟨c,rfl⟩ := unitVector_spans v
    rw [map_smul,centralTransport_unit n]
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨fun a ha v => ?_,fun x p v => ?_⟩
    · simp [unitComponents,Pi.single_eq_of_ne ha]
    · rw [unitComponents_one,unitComponents_one,map_centralTransport,fixed]
  intro hf
  let t : (V) →ₗ[k] (I).1.obj.obj ⟨1⟩ := (unitFiber P).symm.toLinearMap ∘ₗ f 1
  let r : (a : G) → X.1.obj.obj ⟨a⟩ →ₗ[k] (I).1.obj.obj ⟨a⟩ := Pi.single 1 t
  let z : X.1 ⟶ (I).1 := ObjectProperty.homMk (Discrete.natTrans fun ⟨a⟩ => ModuleCat.ofHom (r a))
  have z1 (v : V) : z.hom.app ⟨1⟩ v = (unitFiber P).symm (f 1 v) := by
    change r 1 v = _
    rw [show r 1 = t from Pi.single_eq_same ..]
    rfl
  let g : X ⟶ I := homOfTransport z (by
    intro a b x p v
    by_cases hb : b = 1
    · subst b
      have ha : a = 1 := mul_right_cancel (p.trans (by simp))
      subst a
      rw [z1,z1,fixed,hf.2]
    · exact (ModuleCat.isZero_iff_subsingleton.mp (convolutionUnit_isZero k G b hb)).elim _ _)
  refine ⟨g,?_⟩
  funext a
  apply LinearMap.ext
  intro v
  by_cases ha : a = 1
  · subst a
    rw [unitComponents_one,show g.f = z from rfl,z1,LinearEquiv.apply_symm_apply]
  · simp [unitComponents,Pi.single_eq_of_ne ha,hf.1 a ha]

end CatLib.GroupIndicator.SubgroupMaps
