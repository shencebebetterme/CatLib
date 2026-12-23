/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:53:27 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Growth
public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction

/-! # Splitting over a finite-dimensional left coideal subalgebra

The composition-factor estimate applied to the regular representation of
the ambient Hopf algebra gives a retraction without a separability hypothesis.
-/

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
local notation "F₀" => product c (L)


local notation "A₀" => Functor.obj (FiniteModuleRep.restrict k K.val) (FiniteModuleRep.unit k H)
local notation "ε₀" => counit (R := k) (A := H)

omit [FiniteDimensional k H] in
theorem simple_trivial : Simple (A₀) := by
  have : Simple ((U).obj (A₀)) := inferInstanceAs (Simple (ModuleCat.of k k))
  exact (U).simple_of_simple_obj _

def counitMap : (Q) ⟶ (A₀) where
  hom := ModuleCat.ofHom ((ε₀) ∘ₗ (ι₀))
  comm a x := Bialgebra.counit_mul (R := k) a.val x.val

theorem counit_epi : Epi (counitMap (K := K)) := by
  apply (U).epi_of_epi_map
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro r
  change k at r
  refine ⟨r • (1 : K),?_⟩
  change (ε₀) (r • (1 : H)) = r
  rw [map_smul,Bialgebra.counit_one,smul_eq_mul,mul_one]

theorem ambient_action (a : K) (x : H) :
    (F₀ (A₀)).ρ a (x ⊗ₜ[k] (1 : k)) = (a.val * x) ⊗ₜ[k] (1 : k) := by
  rw [product_action]
  have e : (A₀).eval (1 : k) = (ε₀) ∘ₗ (ι₀) := by
    ext1 y
    exact mul_one ((ε₀) y.val)
  have h : TensorProduct.map LinearMap.id (ε₀) (comul a.val) = a.val ⊗ₜ[k] 1 :=
    lTensor_counit_comul _
  rw [← include_coaction c a,TensorProduct.map_map,LinearMap.id_comp] at h
  have t := congrArg (TensorProduct.map ((L).eval x) (LinearMap.id (R := k) (M := k))) h
  rw [TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp,TensorProduct.map_tmul] at t
  rw [e]
  exact t

def ambientInclusion : (Q) ⟶ F₀ (A₀) where
  hom := ModuleCat.ofHom ((TensorProduct.rid k H).symm.toLinearMap ∘ₗ (ι₀))
  comm a x := (ambient_action c a x.val).symm

theorem ambient_mono : Mono (ambientInclusion c) := by
  apply (U).mono_of_mono_map
  apply (ModuleCat.mono_iff_injective _).mpr
  exact (TensorProduct.rid k H).symm.injective.comp (show Function.Injective (ι₀) from
    Subtype.val_injective)

include c in
/-- Every left coideal subalgebra splits in the ambient Hopf algebra
as a left module over itself. -/
theorem retraction :
    ∃ p : H →ₗ[k] H, (∀ x, p x ∈ K) ∧ (∀ a ∈ K, p a = a) ∧
      ∀ a ∈ K, ∀ x : H, p (a*x) = a * p x := by
  have := simple_trivial (K := K)
  have := counit_epi (K := K)
  have := ambient_mono c
  obtain ⟨r,hr⟩ := HomWeight.split k (Q) (F₀) (product_weight c (L)) (freeIso c (L))
    (growth c (L)) counitMap (ambientInclusion c)
  refine ⟨(ι₀) ∘ₗ r.hom.hom ∘ₗ (TensorProduct.rid k H).symm.toLinearMap,
    fun x => (r.hom.hom (x ⊗ₜ[k] (1 : k))).property,?_,?_⟩
  · intro a ha
    exact congrArg (fun f : (Q) ⟶ (Q) => (ι₀) (f.hom.hom ⟨a,ha⟩)) hr
  · intro a ha x
    have e := r.comm ⟨a,ha⟩ (x ⊗ₜ[k] (1 : k))
    rw [ambient_action] at e
    exact congrArg (ι₀) e

/-- Burciu, Proposition 5.2(2). The field and characteristic are arbitrary.
Only the target coideal needs to be normal. -/
theorem augmentation_iff {L' : Subalgebra k H}
    (l : Stable L'.toSubmodule) (h : Normal K.toSubmodule) :
    augmentationIdeal L' ≤ augmentationIdeal K ↔ L' ≤ K := by
  obtain ⟨p,mem,fix,hp⟩ := retraction h.stable
  refine ⟨le_of_retraction l h p mem (fix 1 K.one_mem) hp,fun t => Submodule.span_mono ?_⟩
  rintro z ⟨a,x,hx,w,rfl⟩
  exact ⟨a,x,t hx,w,rfl⟩

end CatLib.LeftCoideal
