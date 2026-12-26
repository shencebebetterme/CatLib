/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:28:31 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.RightKernel.Grading
public import CatLib.HopfAlgebra.Transport
public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction
public import CatLib.TensorCategory.Reconstruction.SmallBialgebra
public import CatLib.TensorCategory.Reconstruction.MonoidalComparison
public import CatLib.TensorCategory.Crossed.Support

/-! # The Hopf quotient of the neutral component of a faithful grading -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep.GradingCenter
open CategoryTheory MonoidalCategory Coalgebra HopfImage
open scoped TensorProduct Classical FiniteFunctions
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
universe u
variable {k H G : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] [IsAlgClosed k]
    [Fintype (SimpleClass (FiniteModuleRep k H))] [Group G] [Finite G]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance : FusionCategory k (C) := semisimpleFusion k H
variable (d : FusionGrading k (FiniteModuleRep k H) G)
local notation "N" => d.neutralClasses
local notation "Q" => quotient k (N)

theorem kills (f : G → k) :
    (Q) (inclusion d f) = algebraMap k _ (f 1) := by
  rw [← AlgHomClass.commutes (Q)]
  apply FiberEnd.ext k (fiber k (N))
  intro X v
  change X.obj.ρ (algebra d f) v = X.obj.ρ (algebraMap k H (f 1)) v
  rw [homogeneous d f X.property,AlgHom.commutes,Algebra.algebraMap_eq_smul_one]

theorem augmentation_ideal (a : H) :
    (Q) a = 0 ↔ ∃ (u : H) (f : G → k), f 1 = 0 ∧ a = u * inclusion d f := by
  constructor
  · intro ha
    let f (g : G) : k := if g = 1 then 0 else 1
    refine ⟨a,f,by simp [f],?_⟩
    change a = a * element d f
    apply GradingCenter.ext (k := k)
    intro i
    rw [map_mul,action]
    by_cases hi : d.degree i = 1
    · let X : (N).Category := ⟨i.rep,((N).simple_rep i).mpr hi⟩
      have e := quotient_apply k (N) a X
      rw [ha] at e
      change 0 = i.rep.ρ a at e
      rw [← e,zero_mul]
    · simp [f,hi]
  · rintro ⟨u,f,h,rfl⟩
    rw [map_mul,kills,h,map_zero,mul_zero]

/-- The reconstructed algebra is taken in the field universe, so the
same construction can be iterated inside its representation category. -/
abbrev Neutral := (FiniteBialgebra.ofLarge k (image k (N))).A
local notation "B" => Neutral d

def shrink : B ≃ₐc[k] image k (N) := FiniteBialgebra.shrinkEquiv k _

instance neutralHopf : HopfAlgebra k (B) := transportHopfAlgebra (shrink d)

def project : H →ₐc[k] B := (shrink d).symm.toBialgHom.comp (Q)

omit [Finite G] in
theorem project_surjective : Function.Surjective (project d) :=
  (shrink d).symm.surjective.comp (quotient_surjective k (N))

instance neutralSemisimple : IsSemisimpleRing (B) :=
  (project d).toAlgHom.toRingHom.isSemisimpleRing_of_surjective (project_surjective d)

theorem project_kernel (a : H) :
    project d a = 0 ↔ ∃ (u : H) (f : G → k), f 1 = 0 ∧ a = u * inclusion d f := by
  change (shrink d).symm ((Q) a) = 0 ↔ _
  rw [← map_zero (shrink d).symm]
  exact (shrink d).symm.injective.eq_iff.trans (augmentation_ideal d a)

attribute [local instance] FusionGrading.neutralFusionCategory ClosedSimpleClasses.fusionCategory

omit [Finite G] in
theorem fiber_equivalence :
    FiberEquivalent k (fiber k (N)) (FiniteModuleRep.forget k (B)) := by
  have h : FiberEquivalent k (fiber k (N)) (FiniteModuleRep.forget k (image k (N))) :=
    FiberEnd.reconstruction k (fiber k (N)) (fiber_exact k (N))
  exact h.trans (restrict_fiberEquivalent k (shrink d))

end CatLib.FiniteModuleRep.GradingCenter
