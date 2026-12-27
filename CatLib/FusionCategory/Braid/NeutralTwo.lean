/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:22:46 +08:00
-/
module

public import CatLib.FusionCategory.Braid.CommonBoson
public import CatLib.FusionCategory.PrimeDegrees.Solvability
public import CatLib.FusionCategory.Grading.SolvableSubquotients
public import CatLib.FusionCategory.Grading.SolvableExtension
public import CatLib.FusionCategory.Resize

/-! # Solvability from neutral simple dimensions one and two -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]

/-- Move to a linear tensor model in the universes of the prime-degree
theorem. Its braiding is obtained by fully faithful transport. -/
theorem DegreeTwo.Small.solvable (s : DegreeTwo.Small k C) : IsSolvableFusion k C := by
  obtain ⟨D,cat,fc,e,lin,⟨mon⟩⟩ := FusionCategory.exists_standard_model k C
  let := e.inverseMonoidal
  let : BraidedCategory D := BraidedCategory.ofFullyFaithful e.inverse
  let := BraidedFusionCategory.ofExisting k D
  let : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have two : DegreeTwo.Small k D := by
    intro i
    let := simple_obj e.inverse i.rep
    have h := s (SimpleClass.of (e.inverse.obj i.rep))
    rwa [fusionFPDim_iso k (SimpleClass.repOfIso _),
      fusionFPDim_map k e.inverse (fun X Y => (Functor.Monoidal.μIso e.inverse X Y).symm)
        (Functor.Monoidal.εIso e.inverse).symm] at h
  have pow : PrimeDegrees.Powers k D 2 := by
    intro i
    rcases two i with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  exact (HaveEquivalentCenters.ofTensorEquivalence (k := k) e).solvable
    (pow.solvable Nat.prime_two two.integral)

attribute [local instance] ClosedSimpleClasses.fusionCategory FusionGrading.neutralFusionCategory

/-- A faithful grading by a finite solvable group only needs the dimension
bound on its neutral component. -/
theorem FusionGrading.solvable_of_small_neutral [Fintype (SimpleClass C)]
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (γ : FusionGrading k C G) (faithful : γ.IsFaithful)
    (h : ∀ i : SimpleClass C, γ.degree i = 1 →
      fusionFPDim k i.rep = 1 ∨ fusionFPDim k i.rep = 2) :
    IsSolvableFusion k C := by
  let S := γ.neutralClasses
  let := BraidedFusionCategory.ofExisting k S.Category
  apply γ.solvable faithful
  suffices DegreeTwo.Small k S.Category from this.solvable
  intro i
  rw [S.fpDim_obj, ← fusionFPDim_iso k (S.underlyingRepIso i)]
  exact h _ (S.simpleEquiv i).property

end CatLib
