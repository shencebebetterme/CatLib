/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:59:23 +08:00
-/
module

public import CatLib.Classification.RankFive.NearGroupFour.Invariants
public import CatLib.Models.NearGroupFour.Galois
public import CatLib.FusionCategory.FusionMultiplicity.Recognition

/-!
# Recognition of the cyclic and Klein near-group categories

For multiplicity four, every rigid solution is tensor equivalent to a
Galois conjugate of the corresponding integral-symbol model. No pivot,
braiding or unitarity is assumed on the input category.
-/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour
open CategoryTheory FusionMultiplicity TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1250000

namespace Galois

variable (s : Shape) (σ τ : ℂ ≃+* ℂ)

theorem invariant_eq : invariant s (coefficients s σ) = parameter s σ := by
  refine Prod.ext (vacuum s σ) ?_
  cases s
  · rfl
  · exact cyclic_phase σ

theorem tensor_iff :
    IsTensorEquivalent ℂ (Space s σ) (Space s τ) ↔ parameter s σ = parameter s τ := by
  rw [← invariant_eq,← invariant_eq]
  exact equivalent_iff (coefficients s σ) (coefficients s τ)

variable (b c : Marks s)

abbrev representative := realization s (automorphism s b)

theorem chosen_iff :
    IsTensorEquivalent ℂ (representative s b).C (representative s c).C ↔ b = c := by
  rw [← (choices s).injective.eq_iff,Subtype.ext_iff,← parameter_choice,← parameter_choice]
  exact tensor_iff s (automorphism s b) (automorphism s c)

theorem normal_form (R : Solution s) [RigidCategory R.Space] :
    ∃ b : Marks s, IsTensorEquivalent ℂ (representative s b).C R.Space := by
  obtain ⟨i,a⟩ := (choices s).surjective ⟨invariant s R,invariant_allowed R⟩
  exact ⟨i,(equivalent_iff (coefficients s (automorphism s i)) R).mpr
    ((invariant_eq _ _).trans ((parameter_choice s i).trans (congrArg Subtype.val a)))⟩

end Galois

open Galois

variable (s : Shape) {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The label on the right uniquely determines an unmarked tensor class
for objects and morphisms in arbitrary universes. -/
theorem exists_unique (e : Label ≃ SimpleClass C)
    (h : categoryTable ℂ e = RankFive.table (row s)) :
    ∃! b : Marks s, IsTensorEquivalent ℂ (representative s b).C C := by
  have mult (i j l : Label) :
      fusionMultiplicity ℂ (e i).rep (e j).rep (e l).rep =
        Fintype.card {u // (rules s).allows i j l u} := by
    change categoryTable ℂ e i j l = _
    rw [h,← catalog s i j l]
    exact ((channels s).slots_card i j l).symm
  obtain ⟨R,⟨rig⟩,E⟩ := (rules s).exists_equivalent_of_multiplicities ℂ e mult
  obtain ⟨b,w⟩ := normal_form s R
  exact ⟨b,w.trans E,fun c t => (chosen_iff s c b).mp (t.trans (w.trans E).symm)⟩

end CatLib.NearGroupFour
