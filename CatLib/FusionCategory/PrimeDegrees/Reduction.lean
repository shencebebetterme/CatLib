/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:59:06 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.WeakIntegralityIndex

public import CatLib.FusionCategory.Core.Condensation
public import CatLib.FusionCategory.PrimeDegrees.Quotient

/-! # Lifting solvability from local modules over a regular algebra -/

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

/-- Local modules are the neutral component of the faithful grading on the
de-equivariantization. Solvability lifts when the presenting group is solvable. -/
theorem lift_solvable [Group.IsSolvable G] (s : IsSolvableFusion k (reduce j).C) :
    IsSolvableFusion k X.C := by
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
  obtain ⟨γ,hg,comp⟩ := exists_faithful_grading F X.nd
  have neutral : IsSolvableFusion k (γ.Component 1) := by
    let := LocalModules.braidedFusion k A.X et
    let := (LocalModules.braidedFusion k A.X et).rigid
    let U := (γ.component k (Modules F) 1).ι
    let Q := IsLocalModule A.X
    have l (M : γ.Component 1) : Q (U.obj M) :=
      (isTwistedLocal_one A ρ _).mp ((comp 1 _).mp M.property)
    let L := Q.lift U l
    let : L.Monoidal := monoidalLift Q U l
    let : L.Additive := ⟨fun {_ _ _ _} => Q.hom_ext U.map_add⟩
    let : L.Linear k := ⟨fun f c => Q.hom_ext (U.map_smul c f)⟩
    let : L.Full := ⟨fun f => ⟨(γ.component k (Modules F) 1).homMk f.hom,rfl⟩⟩
    exact s.of_full L
  have m := γ.solvable hg neutral
  let : CentralMonObj A.X := RightModules.braidedCentralMonObj A
  let : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let : NeZero (Fintype.card G : k) := ⟨card_ne_zero_of_fullyFaithful F⟩
  let := action F
  let : TensorGroupAction k G (Modules F) := GaloisAlgebra.tensorAction k A ρ
  let e := recovery F
  let : e.functor.Monoidal := comparisonMonoidal A ρ
  let : e.functor.Linear k := ⟨fun f r => EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext
    (MonoidalLinear.smul_whiskerRight r f A.X))⟩
  exact (HaveEquivalentCenters.ofTensorEquivalence e).solvable
    (IsSolvableFusion.equivariantization k G (Modules F) m)

theorem reduction_order {n : ℕ} (size : fusionGlobalFPDim (C := X.C) k = n) :
    ∃ m : ℕ, fusionGlobalFPDim (C := (reduce j).C) k = m ∧ n = Nat.card G ^ 2 * m := by
  let := SimpleClass.fintype k (reduce j).C
  have integral := fusionGlobalFPDim_isIntegral (C := (reduce j).C) k
  rw [reduce_dim,size,← Nat.cast_pow] at integral
  have nz : Nat.card G ^ 2 ≠ 0 := pow_ne_zero 2 Nat.card_pos.ne'
  obtain ⟨m,e⟩ := dvd_of_integral_natCast_div (K := ℝ) nz integral
  refine ⟨m,?_,e⟩
  rw [reduce_dim,size,← Nat.cast_pow,div_eq_iff (Nat.cast_ne_zero.mpr nz),e,Nat.cast_mul,mul_comm]

end CatLib.PrimeDegrees
