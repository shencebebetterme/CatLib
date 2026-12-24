/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:31:47 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Finiteness
public import CatLib.TensorCategory.Equivariantization.Semisimplification
public import CatLib.TensorCategory.Pivotal.SphericalSemisimplification

/-! # The spherical comparison of Etingof–Ostrik 3.15

Both sides carry their tensor category structures on the actual quotient
and equivariantization. The comparison is a linear tensor equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits FusionCenter CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] (G : Type*) [Group G] (C : Type*) [Category* C]
    [TensorCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]

/-- A tensor category remains a tensor category under equivariantization
by any group. Finite length is detected by the exact faithful forgetful functor. -/
@[instance_reducible] def tensorCategory : TensorCategory k (EquivariantObject G C) := by
  letI : LocallyFinite k (EquivariantObject G C) := {
    hom_finite := fun _ _ => FiniteDimensional.of_injective ((forget G C).mapLinearMap k)
      (forget G C).map_injective
    finite_length := HasFiniteLength.of_faithful_exact k (forget G C) }
  letI : IsMultitensorCategory k (EquivariantObject G C) := {}
  letI : IsTensorCategory k (EquivariantObject G C) := {
    unit_scalars := scalarEnd k (𝟙_ (EquivariantObject G C))
      (IsTensorCategory.unit_scalars (k := k) (C := C)) }
  exact TensorCategory.ofExisting k _

variable {G C} [IsAlgClosed k] [Fintype G] [NeZero (Fintype.card G : k)]
    (p : PivotalStructure C) (hs : p.IsTraceSpherical)
    (hp : ∀ g : G, PivotalPair.Preserves (act C g) p p)
local notation "unit" => IsTensorCategory.unit_scalars (k := k) (C := C)
local notation "J" => semisimplificationComparison k p unit hp
local notation "Q" => CyclicTrace.Quot (p.cyclicTrace k)

/-- Proposition 3.15 under the original spherical tensor-category hypotheses.
The comparison sends a projected equivariant object to the object with
projected equivariance maps. -/
theorem semisimplification_commutes :
    letI := tensorCategory k G C
    letI := (equivariantPivot p hp).sphericalSemisimplification k (equivariantPivot_spherical p hp hs)
    letI := p.sphericalSemisimplification k hs
    letI := p.trace_tensorStable k hs
    letI := semisimplificationAction k p unit hp
    letI := semisimplificationTensorAction k p unit hp
    letI := tensorCategory k G Q
    (J).IsEquivalence ∧ (J).Linear k ∧ Nonempty (J).Monoidal := by
  let (X : C) : FiniteDimensional k (X ⟶ X) := LocallyFinite.hom_finite X X
  exact karoubian_semisimplification_commutes k p unit hp
    (p.cyclicTrace k).killsNilpotents_of_abelian (fun X _ => by rw [hs])

end CatLib.EquivariantObject
