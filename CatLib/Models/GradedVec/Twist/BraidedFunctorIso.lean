/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:26:29 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.BraidedTensorDefect
public import CatLib.Models.GradedVec.Twist.BraidedClassification
public import CatLib.Models.GradedVec.TwistedFusion

/-! # Braided functors determined by their values on graded lines (EGNO 8.4.12) -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory GradedVec

universe u
variable {k G H : Type u} [Field k] [IsAlgClosed k] [CommGroup G] [CommGroup H] [Finite G] [Finite H]

/-- Two additive linear braided tensor functors inducing the same map on
homogeneous lines are monoidally naturally isomorphic. -/
theorem exists_monoidalIso_of_lineIso (v : cocycles G kˣ) (w : cocycles H kˣ) :
    letI := twistedBraiding v.property
    letI := twistedBraiding w.property
    ∀ (F F' : Vec v ⥤ Vec w) [F.Additive] [F.Linear k] [F.Braided]
      [F'.Additive] [F'.Linear k] [F'.Braided],
      (∀ a : G, Nonempty (F.obj (line k a) ≅ F'.obj (line k a))) →
      ∃ i : F ≅ F', i.hom.IsMonoidal := by
  let := twistedBraiding v.property
  let := twistedBraiding w.property
  intro F F' _ _ _ _ _ _ lineIso
  apply exists_monoidalIso_of_braided_simpleIso k F F'
  intro i
  let degrees : G ≃ SimpleClass (Vec v) := simpleClassEquiv k
  obtain ⟨a,rfl⟩ := degrees.surjective i
  let e : (degrees a).rep ≅ (show Vec v from line k a) := SimpleClass.repOfIso (line k a)
  exact ⟨F.mapIso e ≪≫ (lineIso a).some ≪≫ F'.mapIso e.symm⟩

end CatLib.AbelianThreeCocycle
