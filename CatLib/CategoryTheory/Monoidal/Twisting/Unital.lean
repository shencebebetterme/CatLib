/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:55:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.TensorGauge
public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # Using the twisting correspondence with Mathlib's strong monoidal functors

Once the image of the unit is isomorphic to the target unit, each tensorator
has a unique compatible unit comparison. A gauge may move that comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

open MonoidalCategory
variable [MonoidalCategory C] [MonoidalCategory D] {F : C ⥤ D}

/-- Forget the unit comparison. -/
def comparison (m : F.Monoidal) : (ofMonoidal C).Comparison (ofMonoidal D) F where
  μ := CategoryTheory.Functor.Monoidal.μIso F
  natural f g := CategoryTheory.Functor.LaxMonoidal.μ_natural F f g
  assoc X Y Z := by
    simpa only [ofMonoidal, right, left, tensorHom_id, id_tensorHom,
      CategoryTheory.Functor.Monoidal.μIso_hom] using
        CategoryTheory.Functor.LaxMonoidal.associativity F X Y Z

/-- The two monoidal structures are explicit parameters, even when their
underlying functors coincide. -/
abbrev MonoidalBetween (m n : F.Monoidal) (e : F ≅ F) : Prop :=
  @NatTrans.IsMonoidal _ _ _ _ _ _ F F e.hom m.toLaxMonoidal n.toLaxMonoidal

theorem intertwines_iff (m n : F.Monoidal) (a : Aut F) :
    Intertwines (comparison m) (comparison n) a ↔ MonoidalBetween m n a.asIso := by
  constructor
  · exact @isMonoidal_of_tensor _ _ _ _ _ _ F F m.toLaxMonoidal n a.asIso.hom
      (a.asIso.app _).isIso_hom
  · intro h
    exact @NatTrans.IsMonoidal.tensor _ _ _ _ _ _ F F a.asIso.hom m.toLaxMonoidal n.toLaxMonoidal h

theorem comparison_injective : Function.Injective (comparison (F := F)) := by
  intro m n h
  have z : MonoidalBetween m n (Iso.refl F) :=
    (intertwines_iff m n 1).mp (by rw [h]; exact (mem_oneCycles _ _).mp (Subgroup.one_mem _))
  apply CategoryTheory.Functor.Monoidal.toLaxMonoidal_injective
  apply CategoryTheory.Functor.LaxMonoidal.ext
  · exact (comp_id _).symm.trans z.unit
  · exact funext fun X => funext fun Y =>
      congrArg (fun p => (p.μ X Y).hom) h

/-- Restore the unique compatible unit comparison. -/
def comparisonEquiv (e : 𝟙_ D ≅ F.obj (𝟙_ C)) :
    F.Monoidal ≃ (ofMonoidal C).Comparison (ofMonoidal D) F where
  toFun := comparison
  invFun p := (coreMonoidalOfAssociativity F e p.μ p.natural (by
    intro X Y Z
    simpa only [ofMonoidal, right, left, tensorHom_id, id_tensorHom] using p.assoc X Y Z)).toMonoidal
  left_inv _ := comparison_injective (constraint_injective (Iso.ext rfl))
  right_inv _ := constraint_injective (Iso.ext rfl)

/-- First cocycles are precisely Mathlib's monoidal automorphisms. -/
theorem oneCycles_iff_monoidal (m : F.Monoidal) (a : Aut F) :
    a ∈ oneCycles (comparison m) ↔ MonoidalBetween m m a.asIso :=
  (mem_oneCycles _ _).trans (intertwines_iff _ _ _)

/-- Second cocycles are in bijection with full strong monoidal structures,
including both directions of the unit and tensor comparisons. -/
def monoidalEquiv (m : F.Monoidal) :
    F.Monoidal ≃ {a // TwoCycle (comparison m) a} :=
  (comparisonEquiv (CategoryTheory.Functor.Monoidal.εIso F)).trans
    (tensoratorEquiv (comparison m))

/-- Isomorphism of unital monoidal structures. -/
def unitalSetoid (F : C ⥤ D) : Setoid F.Monoidal :=
  Setoid.comap comparison (tensorSetoid (ofMonoidal C) (ofMonoidal D) F)

theorem unitalSetoid_iff (m n : F.Monoidal) :
    (unitalSetoid F).r m n ↔ ∃ e, MonoidalBetween m n e := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a.asIso, (intertwines_iff _ _ _).mp h⟩
  · rintro ⟨e,h⟩
    exact ⟨.of e, (intertwines_iff _ _ _).mpr h⟩

/-- The orbit formula for full strong monoidal structures on `F`. -/
def unitalEquiv (m : F.Monoidal) : Quotient (unitalSetoid F) ≃ hTwo (comparison m) :=
  (Quotient.congr (comparisonEquiv (CategoryTheory.Functor.Monoidal.εIso F))
    (fun _ _ => Iff.rfl)).trans (hTwoEquiv (comparison m))

end CatLib.Twisting
