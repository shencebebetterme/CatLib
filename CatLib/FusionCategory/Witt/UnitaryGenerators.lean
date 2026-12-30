/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:02:34 +08:00
-/
module

public import CatLib.FusionCategory.Witt.UnitarySubgroup
public import CatLib.FusionCategory.Fermionic.WeakGeneration
public import CatLib.FusionCategory.Fermionic.UnitaryIsing

/-! # Unitarizable representatives for weakly group-theoretical classes

Both the pointed subgroup and the Ising kernel have unitary representatives.
This gives a unitary representative in the Witt class of every weakly
group-theoretical nondegenerate braided fusion category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

theorem pointedSubgroup_le_unitarizable :
    pointedSubgroup ℂ ≤ unitarizableSubgroup := by
  rw [pointedSubgroup, AddSubgroup.closure_le]
  rintro _ ⟨B,p,rfl⟩
  let := PointedFusionCategory.ofExisting ℂ B.C p
  exact mem_unitarizableSubgroup_iff.mpr ⟨B,rfl,PointedFusionCategory.unitaryModel B.C⟩

theorem ising_mem_unitarizable : classOf Ising.model ∈ unitarizableSubgroup := by
  obtain ⟨Y,u,_,_,e⟩ := Fermionic.unitary_generator
  exact ⟨Y,e,u⟩

theorem isingSubgroup_le_unitarizable :
    isingSubgroup ℂ ≤ unitarizableSubgroup :=
  Fermionic.ising_le _ ising_mem_unitarizable

theorem weak_mem_unitarizable {X : Model ℂ}
    (w : IsWeaklyGroupTheoreticalFusion ℂ X.C) :
    classOf X ∈ unitarizableSubgroup :=
  Fermionic.weak_mem _ pointedSubgroup_le_unitarizable ising_mem_unitarizable w

end CatLib.Witt
