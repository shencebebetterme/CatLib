/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:29:21 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.ForgetFinite
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Free
public import CatLib.HopfAlgebra.QuantumDouble.RegularAction
public import CatLib.HopfAlgebra.YetterDrinfeld.LeftComoduleBasic

/-! # Reconstruction of a left coaction from a relative half-braiding
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra
local notation "U" => forgetFinite k H
local notation "L" => regular k H
variable (Z : RelativeCenter (forgetFinite k H))

/-- The value of the half-braiding at the free generator. -/
def coefficient : Z.1 →ₗ[k] H ⊗[k] Z.1 :=
  (Z.2.β (L)).hom.hom.hom ∘ₗ (TensorProduct.mk k Z.1 H).flip 1

/-- Naturality on an orbit map determines every component. -/
theorem beta_apply (X : FiniteModuleRep k H) (z : Z.1) (x : X.V) :
    (Z.2.β X).hom.hom.hom (z ⊗ₜ[k] x) =
      (X.eval x).rTensor Z.1 (coefficient k H Z z) := by
  let f := (QuantumDouble.regularHomEquiv k H X).symm x
  have h := congrArg (fun g : Z.1 ⊗ (U).obj (L) ⟶ (U).obj X ⊗ Z.1 =>
    g.hom.hom (z ⊗ₜ[k] (1 : H))) (Z.2.naturality f)
  change (Z.2.β X).hom.hom.hom (z ⊗ₜ[k] X.ρ 1 x) = _ at h
  rw [map_one] at h
  exact h

private theorem orbit_tensor :
    (tensor (L) (L)).eval ((1 : H) ⊗ₜ[k] (1 : H)) = comul (R := k) (A := H) := by
  have h : (regular k H).eval (1 : H) = (LinearMap.id : H →ₗ[k] H) :=
    LinearMap.ext fun x => mul_one (x : H)
  rw [eval_tensor, h]
  simp

/-- The hexagon evaluated at two regular generators. -/
theorem coefficient_coassoc (z : Z.1) :
    TensorProduct.assoc k H H Z.1
      ((comul (R := k) (A := H)).rTensor Z.1 (coefficient k H Z z)) =
      (coefficient k H Z).lTensor H (coefficient k H Z z) := by
  let β : Z.1 ⊗[k] H →ₗ[k] H ⊗[k] Z.1 := (Z.2.β (L)).hom.hom.hom
  let s := (1 : H) ⊗ₜ[k] (1 : H)
  have h := congrArg (fun g : Z.1 ⊗ ((U).obj (L) ⊗ (U).obj (L)) ⟶
      (U).obj ((L) ⊗ (L)) ⊗ Z.1 => g.hom.hom (z ⊗ₜ[k] s)) (Z.2.monoidal (L) (L))
  have b := beta_apply k H Z (tensor (L) (L)) z s
  dsimp only [s] at b
  rw [orbit_tensor] at b
  have m : (Functor.Monoidal.μIso (U) (L) (L)).hom = 𝟙 ((U).obj (L) ⊗ (U).obj (L)) := rfl
  erw [m, whiskerLeft_id, id_whiskerRight, id_comp, comp_id] at h
  change (Z.2.β (tensor (L) (L))).hom.hom.hom (z ⊗ₜ[k] s) =
    (TensorProduct.assoc k H H Z.1).symm
      (β.lTensor H (TensorProduct.assoc k H Z.1 H (coefficient k H Z z ⊗ₜ[k] (1 : H)))) at h
  erw [← b, h, LinearEquiv.apply_symm_apply]
  generalize coefficient k H Z z = t
  induction t with
  | tmul a w => rfl
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

theorem coefficient_counit (z : Z.1) :
    (counit (R := k)).rTensor Z.1 (coefficient k H Z z) = (1 : k) ⊗ₜ[k] z := by
  have e : (unit k H).eval (1 : k) = (counit (R := k) (A := H)) :=
    LinearMap.ext fun x => mul_one (counit (R := k) x)
  have h := beta_apply k H Z (unit k H) z (1 : k)
  rw [e] at h
  erw [← h]
  have b := congrArg (fun g : Z.1 ⊗ (U).obj (𝟙_ _) ⟶ 𝟙_ _ ⊗ Z.1 =>
    g.hom.hom (z ⊗ₜ[k] (1 : k))) Z.2.unit
  have m : Functor.OplaxMonoidal.η (U) = 𝟙 _ := rfl
  erw [m, whiskerLeft_id, id_whiskerRight, id_comp, comp_id] at b
  change (Z.2.β (unit k H)).hom.hom.hom (z ⊗ₜ[k] (1 : k)) =
    (TensorProduct.lid k Z.1).symm (TensorProduct.rid k Z.1 (z ⊗ₜ[k] (1 : k))) at b
  erw [b]
  simp

/-- The comodule structure in FGS Lemma 5.1. -/
def coaction : LeftCoaction k H Z.1 where
  coact := coefficient k H Z
  coassoc := LinearMap.ext fun z => (coefficient_coassoc k H Z z).symm
  counit := LinearMap.ext (coefficient_counit k H Z)

/-- A map intertwines all the crossings if and only if it is colinear. -/
theorem comm_iff {Z W : RelativeCenter (forgetFinite k H)} (f : Z.1 ⟶ W.1) :
    (∀ X, f ▷ (U).obj X ≫ (W.2.β X).hom = (Z.2.β X).hom ≫ (U).obj X ◁ f) ↔
      ∀ z, f.hom.hom.lTensor H (coefficient k H Z z) = coefficient k H W (f.hom.hom z) := by
  constructor
  · intro h z
    exact congrArg (fun g : Z.1 ⊗ (U).obj (L) ⟶ (U).obj (L) ⊗ W.1 =>
      g.hom.hom (z ⊗ₜ[k] (1 : H))) (h (L)).symm
  · intro h X
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro z x
    change (W.2.β X).hom.hom.hom (f.hom.hom z ⊗ₜ[k] x) =
      f.hom.hom.lTensor X.V ((Z.2.β X).hom.hom.hom (z ⊗ₜ[k] x))
    erw [beta_apply k H W X, beta_apply k H Z X, ← h]
    generalize coefficient k H Z z = t
    induction t with
    | tmul a w => rfl
    | add s t hs ht => simp only [map_add, hs, ht]

end CatLib.DavydovYetter.Hopf
