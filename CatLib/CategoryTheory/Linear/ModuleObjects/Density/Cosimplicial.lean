/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:31:39 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.BaseChange
public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Interval
public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.FreeMonoidalIso


/-! # Scalar extension commutes with every cosimplicial operator
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits MonoidalCategory CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  [HasFiniteBiproducts D] [HasCokernels D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]
open CatLib.TensorNerve
open scoped TensorProduct

variable (k K) (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal]
  [PreservesFiniteColimits F] {n m : ℕ}

/-- Naturality on pure tensors, including maps that repeat vertices. -/
theorem cochainEquiv_act (f : Fin (n+1) →o Fin (m+1)) (r : K) (s : Cochains F (Fin (n+1))) :
    act f (cochainEquiv k K F n (r ⊗ₜ[k] s)) =
      cochainEquiv k K F m (r ⊗ₜ[k] act f s) := by
  apply cochain_ext k K F m
  intro X
  apply (cancel_epi (freeIso k K F (X.edge (bot_le : ⊥ ≤ ⊤))).hom).mp
  rw [cochainEquiv_free, act_app, act_app]
  let a := (bot_le : ⊥ ≤ f ⊥)
  let b := f.monotone (bot_le : (⊥ : Fin (n+1)) ≤ ⊤)
  let c := (le_top : f ⊤ ≤ ⊤)
  let u := Diagram.square (freeComparison k K F).hom X
  have e := Diagram.extend_natural a b c u
    (s := (extension k K D).map (s.asHom.app (X.restrict f)) ≫ mul (free _) r)
    (t := (cochainEquiv k K F n (r ⊗ₜ[k] s)).asHom.app ((Diagram.image (extension k K C) X).restrict f))
    (cochainEquiv_free k K F n r s (X.restrict f))
  exact e.trans (congrArg (· ≫ u.app ((a.trans b).trans c))
    (extend_free a b c r (Diagram.image F X) (s.asHom.app (X.restrict f))))

/-- The degreewise algebra equivalences form a cosimplicial algebra equivalence. -/
theorem cochainEquiv_natural (f : Fin (n+1) →o Fin (m+1))
    (x : K ⊗[k] Cochains F (Fin (n+1))) :
    actAlg k f (cochainEquiv k K F n x) =
      cochainEquiv k K F m (Algebra.TensorProduct.map (AlgHom.id k K) (actAlg k f) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a s => exact cochainEquiv_act k K F f a s
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end CatLib.ModuleObjects.Density
