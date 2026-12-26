/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:21:37 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.RightKernel.Grading

/-! # Intersection of right centers and the universal grading

The adjoint fusion subcategory acts trivially on all elements of the
intersection. Tensoring by an adjoint object on the left therefore preserves
the scalar on a simple module. This makes the scalar a function of its degree.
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
local instance kernelIntersectionFusion : FusionCategory k (C) := semisimpleFusion k H

namespace rightKernel

omit [Fintype (SimpleClass (FiniteModuleRep k H))] [IsAlgClosed k] [IsSemisimpleRing H]
  [FiniteDimensional k H] in
theorem unit (a : H) : a ∈ rightKernel (𝟙_ (C)) := by
  intro X x r
  apply (TensorProduct.lid k X.V).injective
  erw [leftUnitor_comm X a ((r : k) ⊗ₜ[k] x),TensorProduct.lid_tmul,TensorProduct.lid_tmul,map_smul]

omit [Fintype (SimpleClass (FiniteModuleRep k H))] [IsAlgClosed k] [IsSemisimpleRing H]
  [FiniteDimensional k H] in
theorem mul_tensor {M N : C} {a : H} (h : a ∈ rightKernel M) (j : a ∈ rightKernel N) :
    a ∈ rightKernel (M ⊗ N) := by
  intro X x t
  induction t using TensorProduct.inductionOn with
  | add m n hm hn => simp only [TensorProduct.add_tmul,map_add,hm,hn]
  | tmul m n =>
    apply (TensorProduct.assoc k M.V N.V X.V).injective
    erw [associator_comm M N X,TensorProduct.assoc_tmul,TensorProduct.assoc_tmul,h,j]

omit [Fintype (SimpleClass (FiniteModuleRep k H))] [IsAlgClosed k] [IsSemisimpleRing H]
  [FiniteDimensional k H] in
theorem of_mono {M N : C} (f : N ⟶ M) [Mono f] {a : H} (h : a ∈ rightKernel M) :
    a ∈ rightKernel N := by
  intro X x n
  have mono := (ModuleCat.mono_iff_injective ((forget k H).map f)).mp inferInstance
  obtain ⟨g,hg⟩ := f.hom.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr mono)
  have inj : Function.Injective (f ▷ X).hom.hom := by
    have inv : Function.LeftInverse (TensorProduct.map g (LinearMap.id (R := k) (M := X.V)))
        (f ▷ X).hom.hom := by
      intro z
      change TensorProduct.map g _ (TensorProduct.map f.hom.hom LinearMap.id z) = z
      rw [TensorProduct.map_map,hg,LinearMap.id_comp,TensorProduct.map_id]
      rfl
    exact inv.injective
  apply inj
  change (f ▷ X).hom.hom ((N ⊗ X).ρ a (n ⊗ₜ[k] x)) = (f ▷ X).hom.hom _
  rw [(f ▷ X).comm]
  change (tensor M X).ρ a (TensorProduct.map f.hom.hom LinearMap.id (n ⊗ₜ[k] x)) =
    TensorProduct.map f.hom.hom LinearMap.id _
  rw [TensorProduct.map_tmul,TensorProduct.map_tmul,h]
  rfl

omit [Fintype (SimpleClass (FiniteModuleRep k H))] in
def support (a : H) : ClosedSimpleClasses k (C) :=
  ClosedSimpleClasses.ofTensorClosed k (fun i => a ∈ rightKernel i.rep)
    (of_mono (fusionUnitClassRepIso k).hom (unit a))
    (by
      intro i j l hi hj m
      obtain ⟨f,hf⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
        (Nat.pos_of_ne_zero m)
      let := mono_of_nonzero_from_simple hf
      exact of_mono f (mul_tensor hi hj))

end rightKernel

namespace GradingCenter
local notation "B" => fusionBasedRingData («C» := FiniteModuleRep k H) k
local notation "γ" => fusionUniversalGrading k (FiniteModuleRep k H)
local notation "U" => fusionUniversalGradingGroup k (FiniteModuleRep k H)

theorem adjoint {a : H} (h : ∀ i : I, a ∈ rightCenter i.rep)
    {j : I} (hj : j ∈ (B).adjointSupport Set.univ) : a ∈ rightKernel j.rep := by
  let W := rightKernel.support (k := k) a
  apply (W.simple_rep j).mp
  apply W.isTensor.of_generated k _ hj
  rintro l ⟨i,_,hl⟩
  obtain ⟨f,hf⟩ := (fusion_coeff_ne_zero_iff k _ _ _).mp hl
  let := mono_of_nonzero_from_simple hf
  let := simple_rightDual k i.rep
  let e : (fusionDualClass k i).rep ≅ dual i.rep := SimpleClass.repOfIso (i.repᘁ)
  exact (W.simple_rep l).mpr (rightKernel.of_mono f (rightKernel.of_mono
    (𝟙 i.rep ⊗ₘ e.hom) (h i)))

theorem equal_scalars {a : H} (h : ∀ i : I, a ∈ rightCenter i.rep)
    {s : (I) → k} (hs : ∀ i : I, i.rep.ρ a = s i • 1)
    {x y : I} (eq : (γ).degree x = (γ).degree y) : s x = s y := by
  obtain ⟨z,hz,o⟩ := ((B).universalDegree_eq_iff_sameComponent
    (fusionBasedRingData_isFusion k).2 x y).mp eq
  obtain ⟨f,hf⟩ := (fusion_coeff_ne_zero_iff k _ _ _).mp o
  let := mono_of_nonzero_from_simple hf
  have sc : (tensor z.rep y.rep).ρ a = s y • 1 := by
    apply TensorProduct.ext'
    intro v w
    erw [adjoint h hz y.rep w v,hs]
    simp [TensorProduct.tmul_smul]
    rfl
  let := fiber_nontrivial (Simple.not_isZero x.rep)
  exact smul_left_injective k (one_ne_zero (α := Module.End k x.rep.V))
    ((hs x).symm.trans (HopfImage.inherits k f sc))

local instance universalFinite : Finite (U) := fusionUniversalGradingGroup_finite k (C)

/-- The universal grading acts by all elements of the intersection, with
the value on a degree recovered from any representative in that degree. -/
theorem mem_iff {a : H} : a ∈ (inclusion (γ)).toAlgHom.range ↔
    ∀ i : I, a ∈ rightCenter i.rep := by
  refine ⟨fun h i => le_rightCenter (γ) i.rep h,fun h => ?_⟩
  choose s hs using fun i => rightCenter.scalar (h i)
  let r := Function.surjInv (fusionUniversalGrading_faithful k (C))
  have hr (i : I) : (γ).degree (r ((γ).degree i)) = (γ).degree i :=
    Function.rightInverse_surjInv _ _
  refine ⟨fun g => s (r g),?_⟩
  change element (γ) (fun g => s (r g)) = a
  apply GradingCenter.ext (k := k)
  intro i
  rw [action,hs,equal_scalars h hs (hr i)]

/-- Natale, published Corollary 3.4. The full intersection over all simple
modules is the image of the Hopf algebra of functions on U(Rep H). -/
theorem intersection :
    (inclusion (γ)).toAlgHom.range = ⨅ i : I, rightCenter i.rep := by
  refine le_antisymm ?_ ?_
  · refine le_iInf ?_
    intro i
    exact le_rightCenter (γ) i.rep
  intro a ha
  refine (mem_iff (k := k) (a := a)).mpr ?_
  intro i
  exact (iInf_le (fun j : I => rightCenter j.rep) i) ha

/-- Natale, preprint Corollary 3.6. The same embedding realizes the
maximal central Hopf subalgebra and dominates every central bialgebra map. -/
theorem universal_center :
    Function.Injective (inclusion (γ)) ∧
    (∀ f a, Commute (inclusion (γ) f) a) ∧
    ∀ {K : Type*} [Ring K] [Bialgebra k K] (j : K →ₐc[k] H),
      (∀ x a, Commute (j x) a) → j.toAlgHom.range ≤ (inclusion (γ)).toAlgHom.range := by
  refine ⟨injective (γ) (fusionUniversalGrading_faithful k (C)),central (γ),?_⟩
  intro K _ _ j c
  rw [intersection]
  apply le_iInf
  intro i
  apply (rightCenter.le_iff_scalar (rightCoideal_range _)).mpr
  rintro _ ⟨x,rfl⟩
  let f : i.rep ⟶ i.rep := ⟨ModuleCat.ofHom (i.rep.ρ (j x)),fun a y => by
    have e := congrArg i.rep.ρ (c x a).eq
    rw [map_mul,map_mul] at e
    exact DFunLike.congr_fun e y⟩
  obtain ⟨z,hz⟩ := endomorphism_simple_eq_smul_id k f
  exact ⟨z,congrArg (fun u : i.rep ⟶ i.rep => u.hom.hom) hz.symm⟩

end GradingCenter
end CatLib.FiniteModuleRep
