/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:01:06 +08:00
-/
module

public import CatLib.FusionCategory.PrimeDegrees.Reduction
public import CatLib.FusionCategory.PrimeDegrees.DegreeDescent

/-! # Two-prime degree support under Tannakian reduction -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDegrees
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open ClosedSimpleClasses FusionSeries
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 950000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type (u+1)} [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C]

open Deequivariantization GaloisAlgebra FiniteGroupRepresentations BraidedCategory RightModules
attribute [local instance] FusionGrading.neutralFusionCategory
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000
set_option maxRecDepth 4500
variable {X : Witt.Model k} (j : LinearBraidedEmbedding k (FDRep k G) X.C)

/-- Nondegeneracy forces the de-equivariantization grading to be faithful.
The class-size test makes the presenting group solvable and the local
modules inherit the degree restriction. -/
theorem support_reduction {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (w : IsWeaklyIntegralFusion (C := X.C) k) (sup : Supported k X.C (p^a*q^b)) :
    Group.IsSolvable G ∧ Supported k (reduce j).C (p^a*q^b) := by
  let := j.ff.full
  let := j.ff.faithful
  let F := j.F
  let A := algebra F
  let ρ := mapAction F (functionAlgebra k G) (rightTranslation k G)
  let et := functionAlgebra_connectedEtale F
  let := et.1.1
  let := fusion k A.X et
  let := SimpleClass.fintype k (Modules F)
  let : RigidCategory (Modules F) := (fusion k A.X et).rigid
  let : CentralMonObj A.X := RightModules.braidedCentralMonObj A
  let : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let : NeZero (Fintype.card G : k) := ⟨card_ne_zero_of_fullyFaithful F⟩
  let := action F
  let : TensorGroupAction k G (Modules F) := GaloisAlgebra.tensorAction k A ρ
  obtain ⟨γ,B,_,_,⟨br⟩⟩ := exists_crossed_recovery F
  let := B.gauging
  let := B.gaugedFusion
  let e := recovery F
  let : e.functor.Braided := br
  let : e.functor.Additive := ⟨by
    intro M N f g
    exact EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext (by
      change (f + g) ▷ A.X = f ▷ A.X + g ▷ A.X
      simp))⟩
  let : e.functor.Linear k := ⟨fun f r => EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext
    (MonoidalLinear.smul_whiskerRight r f A.X))⟩
  have hf := (B.gauging_nondegenerate_iff.mp (X.nd.of_equivalence e.functor)).1
  refine ⟨Supported.solvable e sup hp hq w B hf,?_⟩
  let := LocalModules.braidedFusion k A.X et
  let := (LocalModules.braidedFusion k A.X et).rigid
  exact (sup.descent e).of_embedding (D := LocalModules A.X) (IsLocalModule A.X).ι (IsLocalModule A.X).fullyFaithfulι

end CatLib.PrimeDegrees
