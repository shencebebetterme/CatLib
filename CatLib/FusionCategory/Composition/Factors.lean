/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:16:38 +08:00
-/
module

public import CatLib.FusionCategory.Composition.JordanHolder
public import CatLib.FusionCategory.Grading.EquivariantExtension

/-! # Composition factors, length and the effect of a simple group action -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center
  neutralCarriersFusion ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C D : Type (u+1)} [Category.{u} C] [FusionCategory k C]
  [Category.{u} D] [FusionCategory k D]
  {G : Type u} [Group G] [Fintype G]

/-- Composition factors counted with multiplicity. -/
def factors (w : IsWeaklyGroupTheoreticalFusion k C) : Multiset Factor.{u} :=
  (exists_composition w).choose

def length (w : IsWeaklyGroupTheoreticalFusion k C) : ℕ := (factors w).card

theorem Composition.factors_eq {s : List Factor.{u}} (p : Composition k C s)
    (w : IsWeaklyGroupTheoreticalFusion k C) : factors w = (s : Multiset Factor) :=
  Multiset.coe_eq_coe.mpr ((exists_composition w).choose_spec.unique p)

theorem factors_morita (uC : IsWeaklyGroupTheoreticalFusion k C)
    (uD : IsWeaklyGroupTheoreticalFusion k D)
    (m : AreCategoricallyMoritaEquivalent.{u+1,u} k C D) : factors uC = factors uD :=
  Multiset.coe_eq_coe.mpr ((exists_composition uC).choose_spec.morita
    (exists_composition uD).choose_spec m)

theorem length_morita (uC : IsWeaklyGroupTheoreticalFusion k C)
    (uD : IsWeaklyGroupTheoreticalFusion k D)
    (m : AreCategoricallyMoritaEquivalent.{u+1,u} k C D) : length uC = length uD :=
  congrArg Multiset.card (factors_morita uC uD m)

variable [IsSimpleGroup G]

theorem factors_extension [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
    (hf : γ.IsFaithful) (w : IsWeaklyGroupTheoreticalFusion k (γ.Component 1)) :
    factors (γ.weaklyGroupTheoretical hf w) = factor G ::ₘ factors w :=
  (Composition.cons (extension γ hf) (exists_composition w).choose_spec).factors_eq _

open CategoricalGroupAction
variable [CategoricalGroupAction G C] [TensorGroupAction k G C]

/-- Equivariantization and extension contribute the same simple group. -/
theorem factors_equivariantization (w : IsWeaklyGroupTheoreticalFusion k C) :
    factors (IsWeaklyGroupTheoreticalFusion.equivariantization k G C w) =
      factor G ::ₘ factors w := by
  obtain ⟨B,z,γ,hf,t,⟨_⟩,_⟩ := EquivariantObject.exists_graded_partner k G C
  let := SimpleClass.fintype k B.carrier
  have p := (exists_composition w).choose_spec.transfer (HaveEquivalentCenters.ofTensorEquivalence t)
  exact ((Composition.cons (extension γ hf) p).transfer z.symm).factors_eq _

end CatLib.FusionSeries
