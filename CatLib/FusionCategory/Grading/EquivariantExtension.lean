/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:19:48 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GaloisMorita
public import CatLib.FusionCategory.Grading.SolvableSubquotients
public import CatLib.FusionCategory.Grading.WeakSubquotients
public import CatLib.TensorCategory.Equivariantization.RepLinear
public import CatLib.TensorCategory.Equivariantization.Fusion
public import CatLib.TensorCategory.Deequivariantization.RepRecovery
public import CatLib.TensorCategory.Deequivariantization.Fusion

/-! # Equivariantization and graded Morita partners

For a tensor action of G on C, use the central algebra of functions
on G in the equivariantization. Its bimodule category realizes the
graded Morita partner of EGNO 7.12.25, with neutral component C by
de-equivariantization. No braiding on C is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits EquivariantObject FiniteGroupRepresentations
open scoped CentralMonObj Classical
attribute [local instance] Abelian.hasFiniteBiproducts FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u v w
variable (k G : Type u) [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    (C : Type w) [Category.{v} C] [FusionCategory k C]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]

local notation "E" => EquivariantObject G C

/-- In the fusion case of EGNO 7.12.25, the equivariantization admits
a Morita partner faithfully graded by G with neutral component C. -/
theorem EquivariantObject.exists_graded_partner [NeZero (Fintype.card G : k)] :
    ∃ B : FusionModel.{max u v w,v,u} k,
      HaveEquivalentCenters k E B.carrier ∧
      letI := SimpleClass.fintype k B.carrier
      ∃ δ : FusionGrading k B.carrier G, δ.IsFaithful ∧
        ∃ t : C ≌ δ.Component 1, Nonempty t.functor.Monoidal ∧ t.functor.Linear k := by
  let : NeZero (Nat.card G : k) := by rw [Nat.card_eq_fintype_card]; infer_instance
  let K := RegularRep.functor k G C
  let a := RegularRep.frame k G C
  let F := K ⋙ Center.forget (E)
  let ff := a.underlyingFullyFaithful (IsTensorCategory.unit_scalars (k := k) (C := C))
  let : F.Full := ff.full
  let : F.Faithful := ff.faithful
  let A := Deequivariantization.algebra F
  let ρ := GaloisAlgebra.mapAction F (functionAlgebra k G) (rightTranslation k G)
  let : IsIso (GaloisAlgebra.canonicalMap (functionAlgebra k G) (rightTranslation k G)) :=
    functionAlgebra_galois k G
  let : IsIso (GaloisAlgebra.canonicalMap A ρ) :=
    GaloisAlgebra.isIso_canonicalMap_map F (functionAlgebra k G) (rightTranslation k G)
  let : CentralMonObj A.X := Deequivariantization.centralStructure K
  let : GaloisAlgebra.IsCentralAction A ρ := Deequivariantization.translations_central K
  let := Deequivariantization.action F
  let e := a.equivariantRecovery.toFunctor.asEquivalence
  let : e.functor.Monoidal := a.recoveryMonoidal
  let : e.functor.Linear k := a.recovery_linear
  exact GaloisAlgebra.exists_graded_partner k A ρ
    ((functionAlgebra_separable k G).map F _) (Deequivariantization.functionAlgebra_connected F) e

variable [CharZero k]

/-- EGNO 9.8.4, closure under equivariantizations. -/
theorem IsWeaklyGroupTheoreticalFusion.equivariantization
    (h : IsWeaklyGroupTheoreticalFusion k C) : IsWeaklyGroupTheoreticalFusion k E := by
  obtain ⟨B,z,δ,f,t,⟨_⟩,_⟩ := EquivariantObject.exists_graded_partner k G C
  let := SimpleClass.fintype k B.carrier
  exact z.weaklyGroupTheoretical (δ.weaklyGroupTheoretical f
    ((HaveEquivalentCenters.ofTensorEquivalence t).symm.weaklyGroupTheoretical h))

/-- EGNO 9.8.5(i), closure under equivariantizations by solvable groups. -/
theorem IsSolvableFusion.equivariantization [Group.IsSolvable G]
    (h : IsSolvableFusion k C) : IsSolvableFusion k E := by
  obtain ⟨B,z,δ,f,t,⟨_⟩,_⟩ := EquivariantObject.exists_graded_partner k G C
  let := SimpleClass.fintype k B.carrier
  exact z.solvable (δ.solvable f ((HaveEquivalentCenters.ofTensorEquivalence t).symm.solvable h))

end CatLib
