/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:45:18 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Untwist
public import CatLib.CategoryTheory.Abelian.HomWeight

/-! # The action of Hopf modules on modules over a left coideal subalgebra -/

@[expose] public section
noncomputable section
namespace CatLib.LeftCoideal
open Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    {K : Subalgebra k H} (c : Stable K.toSubmodule)
local notation "ι₀" => K.val.toLinearMap
local notation "δ₀" => coaction c

open CategoryTheory MonoidalCategory Limits FiniteModuleRep
local notation "D" => FiniteModuleRep k K
local notation "Q" => regular k K
local notation "L" => regular k H
local notation "U" => FiniteModuleRep.forget k K

variable (X : FiniteModuleRep k H)

def product (Y : D) : D where
  V := X.V ⊗ Y.V
  finite := inferInstanceAs (FiniteDimensional k (X.V ⊗[k] Y.V))
  ρ := Module.endTensorEndAlgHom.comp
    ((Algebra.TensorProduct.map X.ρ Y.ρ).comp (δ₀))

theorem product_action (Y : D) (a : K) (v : X.V) (w : Y.V) :
    (product c X Y).ρ a (v ⊗ₜ[k] w) =
      TensorProduct.map (X.eval v) (Y.eval w) ((δ₀) a) := by
  change Module.endTensorEndAlgHom (Algebra.TensorProduct.map X.ρ Y.ρ ((δ₀) a))
    (v ⊗ₜ[k] w) = _
  generalize (δ₀) a = z
  induction z with
  | tmul x y => rfl
  | add x y hx hy => rw [map_add,map_add,LinearMap.add_apply,map_add,hx,hy]

def productMap {Y Z : D} (f : Y ⟶ Z) : product c X Y ⟶ product c X Z where
  hom := 𝟙 X.V ⊗ₘ f.hom
  comm a z := by
    change TensorProduct.map LinearMap.id f.hom.hom ((product c X Y).ρ a z) =
      (product c X Z).ρ a (TensorProduct.map LinearMap.id f.hom.hom z)
    change X.V ⊗[k] Y.V at z
    induction z with
    | tmul v w =>
      rw [product_action,TensorProduct.map_map,TensorProduct.map_tmul,product_action,
        LinearMap.id_apply,LinearMap.id_comp,eval_map]
    | add r s hr hs => simp only [map_add,hr,hs]

theorem product_weight (S : ShortComplex (D)) (h : S.ShortExact) :
    HomWeight.weight k (Q) (product c X S.X₂) =
      HomWeight.weight k (Q) (product c X S.X₁) + HomWeight.weight k (Q) (product c X S.X₃) := by
  have t := ((h.map_of_exact (U)).splittingOfProjective.map (tensorLeft X.V)).shortExact
  have w : productMap c X S.f ≫ productMap c X S.g = 0 := by
    apply (U).map_injective
    rw [Functor.map_comp,Functor.map_zero]
    exact ((S.map (U)).map (tensorLeft X.V)).zero
  let T := ShortComplex.mk _ _ w
  apply HomWeight.add k (Q) T
  apply ShortExact.reflects_shortExact_of_faithful (U)
  exact t

theorem twist_action (a x : K) (v : X.V) :
    twist c X (v ⊗ₜ[k] (a*x)) = (product c X (Q)).ρ a (twist c X (v ⊗ₜ[k] x)) := by
  change transform c X LinearMap.id _ = (product c X (Q)).ρ a (transform c X LinearMap.id _)
  rw [transform_apply,transform_apply,LinearMap.comp_id,map_mul]
  generalize (δ₀) x = t
  induction t with
  | add y z hy hz => simp only [mul_add,map_add,hy,hz]
  | tmul b y =>
    rw [TensorProduct.map_tmul,product_action]
    generalize (δ₀) a = r
    induction r with
    | add x z hx hz => simp only [add_mul,map_add,hx,hz]
    | tmul d e =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,
        eval_apply,map_mul]
      rfl

def insert (v : X.V) : (Q) ⟶ product c X (Q) where
  hom := ModuleCat.ofHom ((twist c X).toLinearMap ∘ₗ TensorProduct.mk k X.V K v)
  comm a x := twist_action c X a x v

def component (f : Module.Dual k X.V) : product c X (Q) ⟶ (Q) where
  hom := ModuleCat.ofHom (slice f ∘ₗ (twist c X).symm.toLinearMap)
  comm a z := by
    obtain ⟨t,rfl⟩ := (twist c X).surjective z
    change slice f ((twist c X).symm ((product c X (Q)).ρ a (twist c X t))) =
      a * slice f ((twist c X).symm (twist c X t))
    rw [LinearEquiv.symm_apply_apply]
    induction t with
    | tmul v x =>
      rw [← twist_action,LinearEquiv.symm_apply_apply,slice_tmul,slice_tmul,mul_smul_comm]
    | add y z hy hz => simp only [map_add,hy,hz,mul_add]

theorem insert_component (v : X.V) (f : Module.Dual k X.V) :
    insert c X v ≫ component c X f = f v • 𝟙 (Q) := by
  apply hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change slice f ((twist c X).symm (twist c X (v ⊗ₜ[k] x))) = f v • x
  rw [LinearEquiv.symm_apply_apply,slice_tmul]

attribute [local instance] Abelian.hasFiniteBiproducts

def freeIso : product c X (Q) ≅ ⨁ fun _ : Fin (Module.finrank k X.V) => (Q) where
  hom := biproduct.lift fun i => component c X ((Module.finBasis k X.V).coord i)
  inv := biproduct.desc fun i => insert c X (Module.finBasis k X.V i)
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simp [insert_component,biproduct.ι_π,Module.Basis.coord_apply,Finsupp.single_apply,ite_smul]
  hom_inv_id := by
    let b := Module.finBasis k X.V
    rw [biproduct.lift_desc]
    let Y := product c X (Q)
    let ev : (Y ⟶ Y) →ₗ[k] Module.End k Y.V :=
      { toFun := fun a => a.hom.hom
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    apply (show Function.Injective ev from fun _ _ h => hom_ext (ModuleCat.hom_ext h))
    rw [map_sum]
    apply LinearMap.ext
    intro z
    obtain ⟨t,rfl⟩ := (twist c X).surjective z
    induction t with
    | add y z hy hz => simp only [map_add,hy,hz]
    | tmul v x =>
      rw [LinearMap.sum_apply]
      change ∑ i, twist c X (b i ⊗ₜ[k] slice (b.coord i)
        ((twist c X).symm (twist c X (v ⊗ₜ[k] x)))) = twist c X (v ⊗ₜ[k] x)
      simp only [LinearEquiv.symm_apply_apply,slice_tmul,← TensorProduct.smul_tmul,
        Module.Basis.coord_apply]
      rw [← map_sum,← TensorProduct.sum_tmul,b.sum_repr]

end CatLib.LeftCoideal
