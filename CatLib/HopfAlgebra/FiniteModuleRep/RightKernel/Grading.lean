/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:19:31 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.RightKernel.Center
public import CatLib.HopfAlgebra.HigherIndicators.ScalarActions
public import CatLib.HopfAlgebra.FiniteModuleRep.Block
public import CatLib.HopfAlgebra.Functions.Basic
public import CatLib.FusionCategory.Grading.TensorOrder

/-! # The central Hopf subalgebra of a grading

A function on the group acts on each homogeneous module by evaluation
in its degree. Matrix coefficients of the simple modules separate points
of H, and their pairings separate points of the tensor square.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory Coalgebra FiniteDual
open scoped TensorProduct Classical FiniteFunctions
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] [IsAlgClosed k]
    [Fintype (SimpleClass (FiniteModuleRep k H))]
local notation "C" => FiniteModuleRep k H
local notation "I" => SimpleClass (FiniteModuleRep k H)
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance centralGradingFusion : FusionCategory k (C) := semisimpleFusion k H

namespace GradingCenter

omit [Fintype (SimpleClass (FiniteModuleRep k H))] in
theorem ext {a b : H} (h : ∀ i : I, i.rep.ρ a = i.rep.ρ b) : a = b := by
  apply (simpleBlocks k H).injective
  funext i
  apply LinearMap.ext
  intro x
  rw [simpleBlocks_apply,simpleBlocks_apply,h]

omit [Fintype (SimpleClass (FiniteModuleRep k H))] in
theorem tensor_ext {a b : H ⊗[k] H}
    (h : ∀ (i j : I) (x : i.rep.V) (y : j.rep.V),
      TensorProduct.map (i.rep.eval x) (j.rep.eval y) a =
        TensorProduct.map (i.rep.eval x) (j.rep.eval y) b) : a = b := by
  let D := Σ i : I, i.rep.V × Module.Dual k i.rep.V
  let f (p : D) := p.2.2 ∘ₗ p.1.rep.eval p.2.1
  have sep (x y : H) (eq : ∀ i, f i x = f i y) : x = y := by
    apply ext (k := k)
    intro i
    apply LinearMap.ext
    intro v
    apply (Module.evalEquiv k i.rep.V).injective
    exact LinearMap.ext fun φ => eq ⟨i,v,φ⟩
  apply FiniteDual.tensor_ext f f sep sep
  rintro ⟨i,x,φ⟩ ⟨j,y,ψ⟩
  have w (t : H ⊗[k] H) : pair (f ⟨i,x,φ⟩) (f ⟨j,y,ψ⟩) t =
      pair φ ψ (TensorProduct.map (i.rep.eval x) (j.rep.eval y) t) := by
    induction t with
    | add x y ix iy => simp only [map_add,ix,iy]
    | tmul x y => rfl
  rw [w,w,h]

variable {G : Type*} [Group G] (d : FusionGrading k (FiniteModuleRep k H) G)

def element (f : G → k) : H :=
  (simpleBlocks k H).symm (fun i => f (d.degree i) • 1)

theorem action (f : G → k) (i : I) :
    i.rep.ρ (element d f) = f (d.degree i) • 1 := by
  apply LinearMap.ext
  intro x
  rw [← simpleBlocks_apply,element,LinearEquiv.apply_symm_apply]

def algebra : (G → k) →ₐ[k] H where
  toFun := element d
  map_one' := by
    apply ext (k := k)
    intro i
    rw [action,map_one,Pi.one_apply,one_smul]
  map_mul' f g := by
    apply ext (k := k)
    intro i
    rw [action,map_mul,action,action,Pi.mul_apply,smul_mul_assoc,one_mul,smul_smul]
  map_zero' := by
    apply ext (k := k)
    intro i
    rw [action,map_zero,Pi.zero_apply,zero_smul]
  map_add' f g := by
    apply ext (k := k)
    intro i
    rw [action,map_add,action,action,Pi.add_apply,add_smul]
  commutes' r := by
    apply ext (k := k)
    intro i
    rw [action,AlgHom.commutes]
    exact (Algebra.algebraMap_eq_smul_one r).symm

theorem central (f : G → k) (a : H) : Commute (algebra d f) a := by
  change element d f * a = a * element d f
  apply ext (k := k)
  intro i
  rw [map_mul,map_mul,action,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]

theorem homogeneous (f : G → k) {g : G} {X : C} (h : d.component k (C) g X) :
    X.ρ (algebra d f) = f g • 1 := by
  apply HopfImage.linear_ext k (Y := X)
  intro i a ha x
  change X.ρ (element d f) (a.hom.hom x) = f g • a.hom.hom x
  rw [← a.comm,action,h i ⟨a,ha⟩]
  exact map_smul _ _ _

theorem injective (onto : Function.Surjective d.degree) : Function.Injective (algebra d) := by
  intro f g eq
  funext x
  obtain ⟨i,rfl⟩ := onto x
  let := fiber_nontrivial (Simple.not_isZero i.rep)
  apply smul_left_injective k (one_ne_zero (α := Module.End k i.rep.V))
  dsimp only
  rw [← action d f,← action d g]
  exact congrArg i.rep.ρ eq

variable [Finite G]

theorem coproduct (f : G → k) :
    TensorProduct.map (algebra d).toLinearMap (algebra d).toLinearMap (comul f) =
      comul ((algebra d) f) := by
  apply tensor_ext (k := k)
  intro i j x y
  have eval (t : (G → k) ⊗[k] (G → k)) :
      TensorProduct.map (i.rep.eval x) (j.rep.eval y)
        (TensorProduct.map (algebra d).toLinearMap (algebra d).toLinearMap t) =
      pair (FiniteFunctions.ev k (d.degree i)) (FiniteFunctions.ev k (d.degree j)) t •
        (x ⊗ₜ[k] y) := by
    induction t with
    | add a b ha hb => simp only [map_add,ha,hb,add_smul]
    | tmul a b =>
      rw [TensorProduct.map_tmul,TensorProduct.map_tmul,pair_tmul]
      change i.rep.ρ (element d a) x ⊗ₜ[k] j.rep.ρ (element d b) y =
        (a (d.degree i) * b (d.degree j)) • (x ⊗ₜ[k] y)
      rw [action,action]
      simp only [LinearMap.smul_apply,Module.End.one_apply,TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul',smul_smul,mul_comm]
  rw [eval,FiniteFunctions.comul_apply,← tensor_ρ_apply_tmul]
  have hom := homogeneous d f (d.tensor_support ((d.component_simple_rep _ i).mpr rfl)
    ((d.component_simple_rep _ j).mpr rfl))
  exact (DFunLike.congr_fun hom (x ⊗ₜ[k] y)).symm

theorem augmentation (f : G → k) : counit (R := k) (algebra d f) = counit f := by
  have h := homogeneous d f (show d.component k (C) 1 (𝟙_ (C)) from
    (d.component k (C) 1).prop_unit)
  have e := DFunLike.congr_fun h (1 : k)
  change counit (R := k) (algebra d f) * 1 = f 1 * 1 at e
  rwa [mul_one,mul_one] at e

/-- Pull functions on the grading group back to the Hopf center. -/
def inclusion : (G → k) →ₐc[k] H where
  toLinearMap := (algebra d).toLinearMap
  map_one' := map_one (algebra d)
  map_mul' := map_mul (algebra d)
  counit_comp := LinearMap.ext (augmentation d)
  map_comp_comul := LinearMap.ext (coproduct d)

end GradingCenter

omit [Fintype (SimpleClass (FiniteModuleRep k H))] [FiniteDimensional k H]
  [IsSemisimpleRing H] [IsAlgClosed k] in
theorem rightCoideal_range {A : Type*} [Ring A] [Bialgebra k A] (j : A →ₐc[k] H) :
    IsRightCoidealSubalgebra j.toAlgHom.range := by
  rintro _ ⟨a,rfl⟩
  refine ⟨TensorProduct.map j.toAlgHom.rangeRestrict.toLinearMap j.toLinearMap
    (comul a),?_⟩
  rw [TensorProduct.map_map,LinearMap.id_comp]
  exact CoalgHomClass.map_comp_comul_apply j a

namespace GradingCenter
variable {G : Type*} [Group G] [Finite G] (d : FusionGrading k (FiniteModuleRep k H) G)

theorem le_rightCenter (X : C) [Simple X] :
    (inclusion d).toAlgHom.range ≤ rightCenter X := by
  apply (rightCenter.le_iff_scalar (rightCoideal_range _)).mpr
  rintro _ ⟨f,rfl⟩
  exact ⟨_,homogeneous d f ((d.component k _ _).prop_of_iso (SimpleClass.repOfIso X)
    ((d.component_simple_rep _ _).mpr rfl))⟩

end GradingCenter
end CatLib.FiniteModuleRep
