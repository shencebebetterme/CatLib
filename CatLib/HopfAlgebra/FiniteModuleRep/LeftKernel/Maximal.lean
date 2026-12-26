/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:00:56 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Lift

/-! # The largest Hopf subalgebra acting by scalars -/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory MonoidalCategory Coalgebra FiniteModuleRep
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] [IsAlgClosed k]
    [Fintype (SimpleClass (FiniteModuleRep k H))]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance scalarMaxFusion : FusionCategory k (C) := semisimpleFusion k H
variable (X : FiniteModuleRep k H)
local notation "S" => generated k X
local notation "Q" => quotient k (S)
local notation "E" => image k (S)
local notation "P" => tensorPowerObject X
local notation "Γ" => scalars k X
local notation "J" => groupLikeSubgroupMap k (E) (Γ)


local notation "F" => fiber k (S)
local instance scalarMaxSubcategory : FusionCategory k (S).Category := (S).fusionCategory
local instance scalarMaxExact : CategoryTheory.Limits.PreservesFiniteLimits (S).property.ι :=
  (S).exactInclusion.1

/-- On a simple generator central elements act by scalars, with no
grouplike condition on the element. -/
theorem simple_central_scalar [Simple X] {b : E} (h : ∀ a : E, Commute b a) :
    ∃ z : k, action k X b = z • 1 := by
  let f : X ⟶ X := ⟨ModuleCat.ofHom (action k X b), fun a x => by
    have e := congrArg (action k X) (h ((Q) a)).eq
    rw [map_mul,map_mul,action_quotient] at e
    exact DFunLike.congr_fun e x⟩
  obtain ⟨z,hz⟩ := endomorphism_simple_eq_smul_id k f
  exact ⟨z,congrArg (fun u : X ⟶ X => u.hom.hom) hz.symm⟩

variable {K : Type*} [Ring K] [Bialgebra k K] (j : K →ₐc[k] image k (generated k X))

/-- The coproduct promotes a scalar action on X to a scalar action on each power. -/
theorem bialgebra_scalar_powers (s : ∀ a, ∃ z : k, action k X (j a) = z • 1) (n : ℕ) :
    ∀ a, ∃ z : k, ((j a).asHom.app ⟨(P) n,power_mem k X n⟩).hom = z • (1 : Module.End k ((P) n).V) := by
  induction n with
  | zero =>
    intro a
    obtain ⟨b,hb⟩ := quotient_surjective k (S) (j a)
    rw [← hb]
    exact ⟨counit (R := k) b,rfl⟩
  | succ n ih =>
    intro a
    let := (fiber_exact k (S)).finite
    let Y : (S).Category := ⟨X,mem k X⟩
    let Z : (S).Category := ⟨(P) n,power_mem k X n⟩
    let r := ℛ k a
    choose u hu using s
    choose v hv using ih
    refine ⟨∑ i ∈ r.index, u (r.left i) * v (r.right i),?_⟩
    apply TensorProduct.ext'
    intro x y
    have h := FiberEnd.comul_apply k (F) (j a) (X := Y) (Y := Z) x y
    have eq : FiberEnd.comul k (F) (j a) =
        TensorProduct.map j.toLinearMap j.toLinearMap (comul (R := k) a) :=
      (CoalgHomClass.map_comp_comul_apply j a).symm
    rw [eq,← r.eq,map_sum,map_sum] at h
    refine h.symm.trans ?_
    change _ = (∑ i ∈ r.index, u (r.left i) * v (r.right i)) • (x ⊗ₜ[k] y)
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [TensorProduct.map_tmul,TensorProduct.map_tmul]
    change action k X (j (r.left i)) x ⊗ₜ[k]
      ((j (r.right i)).asHom.app ⟨(P) n,power_mem k X n⟩).hom y = _
    rw [hu,hv]
    change (u _ • x) ⊗ₜ[k] (v _ • y) = _
    rw [← TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul]

variable [Nontrivial X.V] [CharZero k]

theorem scalar_maximal (s : ∀ a, ∃ z : k, action k X (j a) = z • 1) (a : K) :
    j a ∈ Set.range (J) := by
  obtain ⟨b,hb⟩ := quotient_surjective k (S) (j a)
  rw [← hb]
  apply scalar_image k X
  intro n
  obtain ⟨z,hz⟩ := bialgebra_scalar_powers k X j s n a
  rw [← hb] at hz
  exact ⟨z,hz⟩

theorem central_maximal [Simple X] (c : ∀ a b, Commute (j a) b) (a : K) :
    j a ∈ Set.range (J) :=
  scalar_maximal k X j (fun x => simple_central_scalar k X (c x)) a

end CatLib.HopfImage
