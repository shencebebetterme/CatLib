/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:31:57 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DimensionFourIsing
public import CatLib.FusionCategory.Resize
public import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # The two tensor categorifications of the Ising ring

The two Tambara–Yamagami normalizations realize the prescribed based ring.
We reduce an arbitrary complex fusion category to a standard model and
apply reconstruction there. Uniqueness holds even after the marking is
forgotten, while the equivalence itself preserves each basis label.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory TensorCategory TambaraYamagami
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The two tensor categories with Ising fusion rules. -/
abbrev TensorModel (ε : ℤˣ) :=
  TambaraYamagami.Category (cyclicBicharacter 2) (cyclicTau 2 ε)

/-- The based-ring identification for the chosen normalization. -/
def tensorMarking (ε : ℤˣ) : Marking (TensorModel ε) :=
  (FusionTable.Realization.ofTable ℂ (RankThree.table_laws .ising) (TensorModel ε) _
    ((categoryTable_eq (cyclicBicharacter 2) (cyclicTau 2 ε) isingLabels).trans
      ising_table.symm)).identification

/-- Forgetting the labels does not identify the two normalizations. -/
theorem tensor_iff (ε δ : ℤˣ) :
    IsTensorEquivalent ℂ (TensorModel ε) (TensorModel δ) ↔ ε = δ := by
  rw [← cyclic_two_equivalent_iff, isTensorEquivalent_iff]
  constructor
  · rintro ⟨E,m,_,lin⟩
    exact ⟨E,⟨m⟩,lin⟩
  · rintro ⟨E,⟨m⟩,lin⟩
    exact ⟨E,m,Functor.additive_of_preserves_binary_products E.functor,lin⟩

variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]

/-- Every categorification has a unique tensor sign, including categories
in arbitrary object and morphism universes. -/
theorem Marking.existsUnique_tensor (Q : Marking C) :
    ∃! ε : ℤˣ, IsTensorEquivalent ℂ C (TensorModel ε) := by
  obtain ⟨D,cat,fus,E,lin,⟨mon⟩⟩ := FusionCategory.exists_standard_model ℂ C
  let := Functor.additive_of_preserves_binary_products E.functor
  let := SimpleClass.fintype ℂ D
  obtain ⟨dim,np⟩ := marking_iff.mp ⟨Q.transport E⟩
  obtain ⟨ε,F,⟨m⟩,l⟩ := FusionGrading.isingEquivalence_of_four_nonpointed dim np
  have h : IsTensorEquivalent ℂ C (TensorModel ε) := by
    let := Functor.additive_of_preserves_binary_products F.functor
    exact (isTensorEquivalent_iff _ _ _).mpr ⟨E.trans F, inferInstanceAs
      ((E.functor ⋙ F.functor).Monoidal), inferInstanceAs ((E.functor ⋙ F.functor).Additive),
      inferInstanceAs ((E.functor ⋙ F.functor).Linear ℂ)⟩
  exact ⟨ε,h,fun δ g => (tensor_iff δ ε).mp (g.symm.trans h)⟩

/-- The representative is unique also for equivalences respecting the
given isomorphism of based Grothendieck rings. -/
theorem Marking.existsUnique_based (Q : Marking C) :
    ∃! ε : ℤˣ, Q.BasedEquivalent (tensorMarking ε) := by
  simpa only [Q.based_iff] using Q.existsUnique_tensor

/-- The sign of the normalized three-spin associator. -/
def Marking.sign (Q : Marking C) : ℤˣ := Q.existsUnique_tensor.exists.choose

theorem Marking.tensor (Q : Marking C) :
    IsTensorEquivalent ℂ C (TensorModel Q.sign) :=
  Q.existsUnique_tensor.exists.choose_spec

theorem Marking.tensor_iff_sign (Q : Marking C) (ε : ℤˣ) :
    IsTensorEquivalent ℂ C (TensorModel ε) ↔ Q.sign = ε :=
  ⟨fun h => Q.existsUnique_tensor.unique Q.tensor h, fun e => e ▸ Q.tensor⟩

@[simp] theorem sign_tensorMarking (ε : ℤˣ) : (tensorMarking ε).sign = ε :=
  ((tensorMarking ε).tensor_iff_sign ε).mp ((tensor_iff ε ε).mpr rfl)

/-- The complete invariant on pairs of arbitrary marked categories. -/
theorem Marking.based_iff_sign (Q : Marking C) (R : Marking D) :
    Q.BasedEquivalent R ↔ Q.sign = R.sign := by
  rw [Q.based_iff, ← Q.tensor_iff_sign]
  exact ⟨fun h => h.trans R.tensor, fun h => h.trans R.tensor.symm⟩

end CatLib.Ising
