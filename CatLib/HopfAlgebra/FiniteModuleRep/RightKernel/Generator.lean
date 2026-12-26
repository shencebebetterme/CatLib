/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:48:03 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.FusionCategory.Grading.NormalGenerator
public import CatLib.HopfAlgebra.FiniteModuleRep.RightKernel.Intersection
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.FaithfulCenter

/-! # Two centrality criteria for the right center of a tensor generator -/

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
local instance generatorCenterFusion : FusionCategory k (C) := semisimpleFusion k H


omit [Fintype (SimpleClass (FiniteModuleRep k H))] in
theorem rightKernel.support_iff {a : H} {M : C} :
    (support (k := k) a).property M ↔ a ∈ rightKernel M := by
  refine ⟨?_,fun h i hi => ?_⟩
  · intro h Y y m
    let v (z : Y.V) : M.V →ₗ[k] (M.V ⊗[k] Y.V) := (TensorProduct.mk k M.V Y.V).flip z
    suffices (tensor M Y).ρ a ∘ₗ v y = v (Y.ρ a y) from DFunLike.congr_fun this m
    apply HopfImage.linear_ext k (Y := M)
    intro i f hf w
    have mem : a ∈ rightKernel i.rep := h i ⟨f,hf⟩
    have e := (f ▷ Y).comm a (w ⊗ₜ[k] y)
    change TensorProduct.map f.hom.hom LinearMap.id ((tensor i.rep Y).ρ a (w ⊗ₜ[k] y)) =
      (tensor M Y).ρ a (TensorProduct.map f.hom.hom LinearMap.id (w ⊗ₜ[k] y)) at e
    rw [mem,TensorProduct.map_tmul,TensorProduct.map_tmul] at e
    exact e.symm
  · obtain ⟨f,hf⟩ := hi
    let := mono_of_nonzero_from_simple hf
    exact of_mono f h

namespace GradingCenter
local notation "γ" => fusionUniversalGrading k (FiniteModuleRep k H)
local notation "U" => fusionUniversalGradingGroup k (FiniteModuleRep k H)
local instance generatorFinite : Finite (U) := fusionUniversalGradingGroup_finite k (C)

variable {X : FiniteModuleRep k H}

/-- For a tensor generator commuting with its dual, every element of the
right center belongs to the universal grading algebra. -/
theorem le_of_normal (h : IsTensorGenerator X)
    (normal : Commute (fusionObjectClass k X) (fusionObjectClass k Xᘁ)) :
    rightCenter X ≤ (inclusion (γ)).toAlgHom.range := by
  intro a ha
  apply mem_iff.mpr
  intro i
  let W := rightKernel.support (k := k) a
  apply rightKernel.support_iff.mp
  exact h.adjoint_mem k normal W.isTensor (rightKernel.support_iff.mpr ha) i

theorem eq_of_normal [Simple X] (h : IsTensorGenerator X)
    (normal : Commute (fusionObjectClass k X) (fusionObjectClass k Xᘁ)) :
    rightCenter X = (inclusion (γ)).toAlgHom.range :=
  le_antisymm (le_of_normal h normal) (le_rightCenter (γ) X)

/-- A bialgebra mapping into the right center of any tensor generator
lands in the universal grading algebra. -/
theorem range_le_of_generator (h : IsTensorGenerator X)
    {K : Type*} [Ring K] [Bialgebra k K] (j : K →ₐc[k] H)
    (inc : j.toAlgHom.range ≤ rightCenter X) :
    j.toAlgHom.range ≤ (inclusion (γ)).toAlgHom.range := by
  rw [intersection]
  apply le_iInf
  intro i
  apply (rightCenter.le_iff_scalar (rightCoideal_range j)).mpr
  rintro _ ⟨a,rfl⟩
  obtain ⟨n,hn⟩ := (isTensorGenerator_iff_powerGenerates k X).mp h i
  let q := HopfImage.quotient k (HopfImage.generated k X)
  obtain ⟨z,hz⟩ := HopfImage.bialgebra_scalar_powers k X (q.comp j)
    (fun b => rightCenter.scalar (inc (show j b ∈ j.toAlgHom.range from ⟨b,rfl⟩))) n a
  exact ⟨z,HopfImage.simple_scalar k X hn hz⟩

theorem central_of_normal (h : IsTensorGenerator X)
    (normal : Commute (fusionObjectClass k X) (fusionObjectClass k Xᘁ)) :
    rightCenter X ≤ Subalgebra.center k H := by
  intro a ha
  obtain ⟨f,rfl⟩ := le_of_normal h normal ha
  exact Subalgebra.mem_center_iff.mpr fun b => (central (γ) f b).symm.eq

theorem central_of_generator (h : IsTensorGenerator X)
    {K : Type*} [Ring K] [Bialgebra k K] (j : K →ₐc[k] H)
    (inc : j.toAlgHom.range ≤ rightCenter X) : ∀ x a, Commute (j x) a := by
  intro x a
  obtain ⟨f,hf⟩ := range_le_of_generator h j inc (show j x ∈ j.toAlgHom.range from ⟨x,rfl⟩)
  exact (show inclusion (γ) f = j x from hf) ▸ central (γ) f a

theorem range_iff_central [Simple X] (h : IsTensorGenerator X)
    {K : Type*} [Ring K] [Bialgebra k K] (j : K →ₐc[k] H) :
    j.toAlgHom.range ≤ rightCenter X ↔ ∀ x a, Commute (j x) a :=
  ⟨central_of_generator h j,fun c =>
    (universal_center (k := k) (H := H)).2.2 j c |>.trans (le_rightCenter (γ) X)⟩

end GradingCenter
end CatLib.FiniteModuleRep
