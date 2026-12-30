/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:47:42 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Semilinear equivalence on graded spaces induced by a field automorphism -/

@[expose] public section
noncomputable section
namespace CatLib.FusionChannels.Semilinear
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
universe u
variable {k I : Type u} [Field k] (σ : k ≃+* k)

def coordinates {J : Type*} {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    (w : ∀ j, V j ≃ₛₗ[(σ : k →+* k)] V j) :
    (∀ j, V j) ≃ₛₗ[(σ : k →+* k)] (∀ j, V j) where
  toEquiv := Equiv.piCongrRight fun j => (w j).toEquiv
  map_add' _ _ := funext fun j => map_add (w j) _ _
  map_smul' _ _ := funext fun j => map_smulₛₗ (w j) _ _

def coefficients (X : GradedVec k I) (i : I) :
    Fiber X i ≃ₛₗ[(σ : k →+* k)] Fiber X i := by
  let B := (Module.finBasis k (Fiber X i)).equivFun
  let u : k ≃ₛₗ[(σ : k →+* k)] k := {
    toEquiv := σ.toEquiv
    map_add' := map_add σ
    map_smul' := map_mul σ }
  exact B.trans ((coordinates σ (V := fun _ : Fin (Module.finrank k (Fiber X i)) => k) (fun _ => u)).trans B.symm)

variable {σ}
def transfer {X Y : GradedVec k I} (f : X ⟶ Y)
    (x : ∀ i, Fiber X i ≃ₛₗ[(σ : k →+* k)] Fiber X i)
    (y : ∀ i, Fiber Y i ≃ₛₗ[(σ : k →+* k)] Fiber Y i) : X ⟶ Y :=
  hom fun i => (y i).toLinearMap.comp ((component f i).comp (x i).symm.toLinearMap)

theorem transfer_apply {X Y : GradedVec k I} (f : X ⟶ Y)
    (x : ∀ i, Fiber X i ≃ₛₗ[(σ : k →+* k)] Fiber X i)
    (y : ∀ i, Fiber Y i ≃ₛₗ[(σ : k →+* k)] Fiber Y i)
    (i : I) (v : Fiber X i) :
    component (transfer (σ := σ) f x y) i (x i v) = y i (component f i v) := by
  change y i (component f i ((x i).symm (x i v))) = _
  rw [LinearEquiv.symm_apply_apply]

variable (σ)
variable (I) in
def functor : GradedVec k I ⥤ GradedVec k I where
  obj X := X
  map {X Y} f := transfer (σ := σ) f (coefficients σ X) (coefficients σ Y)
  map_id X := by
    apply hom_ext
    intro i
    ext v
    obtain ⟨v,rfl⟩ := (coefficients σ X i).surjective v
    rw [transfer_apply,component_id,component_id]
  map_comp {X Y Z} f g := by
    apply hom_ext
    intro i
    ext v
    obtain ⟨v,rfl⟩ := (coefficients σ X i).surjective v
    rw [component_comp,transfer_apply,component_comp,transfer_apply,transfer_apply]


local notation "F" => functor (I := I) σ

theorem map_apply {X Y : GradedVec k I} (f : X ⟶ Y) (i : I) (v : Fiber X i) :
    component ((F).map f) i (coefficients σ X i v) =
      coefficients σ Y i (component f i v) :=
  transfer_apply (σ := σ) f _ _ i v

theorem map_smul {X Y : GradedVec k I} (r : k) (f : X ⟶ Y) :
    (F).map (r • f) = σ r • (F).map f := by
  apply hom_ext
  intro i
  ext v
  obtain ⟨v,rfl⟩ := (coefficients σ X i).surjective v
  change component ((F).map (r • f)) i (coefficients σ X i v) =
    σ r • component ((F).map f) i (coefficients σ X i v)
  rw [map_apply,map_apply]
  exact map_smulₛₗ (coefficients σ Y i) r (component f i v)

instance : (F).Faithful where
  map_injective {X Y f g} h := by
    apply hom_ext
    intro i
    ext v
    apply (coefficients σ Y i).injective
    rw [← map_apply,← map_apply,h]

instance : (F).Full where
  map_surjective {X Y} f := by
    let g := transfer (σ := σ.symm) (X := X) (Y := Y) f
      (fun i => (coefficients σ X i).symm) (fun i => (coefficients σ Y i).symm)
    refine ⟨g,?_⟩
    apply hom_ext
    intro i
    ext v
    obtain ⟨v,rfl⟩ := (coefficients σ X i).surjective v
    rw [map_apply]
    change coefficients σ Y i ((coefficients σ Y i).symm
      (component f i (coefficients σ X i v))) = _
    rw [LinearEquiv.apply_symm_apply]

instance : (F).EssSurj where
  mem_essImage X := ⟨X,⟨Iso.refl _⟩⟩

instance : (F).IsEquivalence where

end CatLib.FusionChannels.Semilinear
