/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.TensorCategory.Pivotal.DualTrace

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib
open scoped Classical

namespace CatLib.RankTwo

set_option backward.isDefEq.respectTransparency false

export CatLib.FusionCenter
  (leftQuantumTrace_cyclic pivotalDimension_iso rightMate_sum rightDualBiproductIso)

section Fusion

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- In a rank-two fusion category the duality permutation fixes both labels. -/
theorem dualClass_fixed (hrank : Fintype.card (SimpleClass C) = 2) (i : SimpleClass C) :
    fusionDualClass k i = i := by
  let B := fusionBasedRingData (C := C) k
  let e := fusionUnitClass (C := C) k
  have hdual : B.dual e = e := by
    apply B.basis.injective
    rw [← B.anti_basis, show B.basis e = 1 from fusionClassBasis_unit k, map_one]
    rfl
  change B.dual i = i
  by_cases hi : i = e
  · simpa [hi] using hdual
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
      (show (Finset.univ.erase e).card = 1 by simp [Finset.card_erase_of_mem, hrank])
    have unique (j : SimpleClass C) (hj : j ≠ e) : j = a := by
      have hj' : j ∈ Finset.univ.erase e := by simp [hj]
      simpa [ha] using hj'
    exact (unique _ fun he => hi (B.dual.injective (he.trans hdual.symm))).trans (unique i hi).symm

include k in
/-- Every object of a rank-two fusion category, including arbitrary finite sums, is
isomorphic to its right dual. -/
theorem object_selfDual (hrank : Fintype.card (SimpleClass C) = 2) (X : C) :
    Nonempty (X ≅ Xᘁ) := by
  have simpleCase (T : C) [Simple T] : Nonempty (T ≅ Tᘁ) := by
    let i := SimpleClass.of T
    let er := SimpleClass.repOfIso T
    let := simple_rightDual k i.rep
    have hclass : SimpleClass.of (i.repᘁ) = SimpleClass.of i.rep :=
      (dualClass_fixed k hrank i).trans (SimpleClass.of_rep i).symm
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp hclass
    exact ⟨er.symm ≪≫ e.symm ≪≫ (dualIso er).symm⟩
  obtain ⟨n, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) X
  let (j : Fin n) : Simple (V j) := hV j
  exact ⟨e ≪≫ biproduct.mapIso (fun j => (simpleCase (V j)).some) ≪≫
    (rightDualBiproductIso V).symm ≪≫ dualIso e⟩

include k in
/-- In rank two a pivotal structure satisfies the spherical dimension identity
on all objects. -/
theorem pivotal_is_spherical (hrank : Fintype.card (SimpleClass C) = 2)
    (p : PivotalStructure C) : p.IsSpherical := by
  intro X
  obtain ⟨e⟩ := object_selfDual k hrank X
  exact pivotalDimension_iso p e

end Fusion

end CatLib.RankTwo
