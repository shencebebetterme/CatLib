/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:29:05 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Retracts
public import CatLib.CategoryTheory.Abelian.Fitting

/-! # Relative essentiality and minimality

For a faithful functor, splitting after application of the functor
already implies epimorphy in the source category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {P Q V : C} {p : P ⟶ V} {q : Q ⟶ V}

/-- No proper subobject of the domain still surjects with a splitting after `U`. -/
def RelativeEssential (U : C ⥤ D) (p : P ⟶ V) : Prop :=
  ∀ ⦃Q : C⦄ (i : Q ⟶ P) [Mono i] [IsSplitEpi (U.map (i ≫ p))], IsIso i

/-- Endomorphisms over `V` are invertible. -/
def RightMinimal (p : P ⟶ V) : Prop :=
  ∀ f : P ⟶ P, f ≫ p = p → IsIso f

theorem RightMinimal.essential (hm : RightMinimal p) (hp : IsProjectiveRelativeTo U P) :
    RelativeEssential U p := by
  intro Q i hi hs
  obtain ⟨f, hf⟩ := hp (i ≫ p) p
  have := hm (f ≫ i) (by rw [assoc, hf])
  have := epi_of_epi f i
  exact isIso_of_mono_of_epi i

theorem RelativeEssential.minimal (he : RelativeEssential U p)
    (finite : HasFiniteLength P) [IsSplitEpi (U.map p)] : RightMinimal p := by
  intro f hf
  have e : IsSplitEpi (U.map (image.ι f ≫ p)) := by
    refine IsSplitEpi.mk' ⟨section_ (U.map p) ≫ U.map (factorThruImage f), ?_⟩
    rw [assoc, ← U.map_comp, image.fac_assoc, hf, IsSplitEpi.id]
  have := he (image.ι f)
  have ep : Epi f := by rw [← image.fac f]; infer_instance
  exact finite.isIso_of_epi f

/-- FGS Lemma 2.11. -/
theorem minimal_iff_essential (hp : IsProjectiveRelativeTo U P)
    (finite : HasFiniteLength P) [IsSplitEpi (U.map p)] :
    RightMinimal p ↔ RelativeEssential U p :=
  ⟨fun hm => hm.essential hp, fun he => he.minimal finite⟩

/-- A relative projective cover in the sense of FGS Definition 2.12. -/
structure IsRelativeCover (U : C ⥤ D) (p : P ⟶ V) : Prop where
  projective : IsProjectiveRelativeTo U P
  split : IsSplitEpi (U.map p)
  essential : RelativeEssential U p

end CatLib
