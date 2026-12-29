/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:01:19 +08:00
-/
module

public import CatLib.FusionCategory.CondensableTransport
public import CatLib.FusionCategory.CondensableVacuum
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.TensorCategory.Ribbon.Properties
public import CatLib.TensorCategory.Ribbon.Structure

/-! # Invariants of connected étale algebra classes

A linear braided equivalence acts on the multiplicity vector of an
algebra by relabeling the simples. If it also preserves a prescribed
twist, it preserves triviality of the twist on the algebra. This
condition is meaningful even without positivity of dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.CondensableAlgebraClass
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]

/-- The simple multiplicity vector of the underlying object. -/
def multiplicity (x : CondensableAlgebraClass k C) (i : SimpleClass C) : ℕ :=
  Quotient.lift (fun A : (condensableAlgebras k C).FullSubcategory =>
    Module.finrank k (i.rep ⟶ A.obj.X))
    (by
      rintro _ _ ⟨e⟩
      exact (Linear.homCongr k (Iso.refl i.rep)
        (((condensableAlgebras k C).ι ⋙ Mon.forget C).mapIso e)).finrank_eq) x

@[simp] theorem multiplicity_of {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
    (i : SimpleClass C) :
    (of h).multiplicity i = Module.finrank k (i.rep ⟶ A) := rfl

theorem multiplicity_map (E : LinearBraidedEquivalence k C D)
    (x : CondensableAlgebraClass k C) (i : SimpleClass C) :
    (E.condensableClasses x).multiplicity (SimpleClass.equivOfEquivalence E.equiv i) =
      x.multiplicity i := by
  refine Quotient.inductionOn x ?_
  intro A
  exact (Linear.homCongr k (SimpleClass.mapRepIso E.equiv.functor i)
    (Iso.refl (E.equiv.functor.obj A.obj.X))).finrank_eq.trans
    (LinearEquiv.ofBijective (E.equiv.functor.mapLinearMap k)
      (E.equiv.fullyFaithfulFunctor.map_bijective i.rep A.obj.X)).finrank_eq.symm

theorem fpDim_eq_of_multiplicity_eq [IsAlgClosed k] {x y : CondensableAlgebraClass k C}
    (h : ∀ i, x.multiplicity i = y.multiplicity i) : x.fpDim = y.fpDim := by
  revert h
  refine Quotient.inductionOn₂ x y ?_
  intro A B h
  let := SimpleClass.fintype k C
  change fusionFPDim k A.obj.X = fusionFPDim k B.obj.X
  rw [fusionFPDim_sum_simples, fusionFPDim_sum_simples]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun n : ℕ => (n : ℝ) * fusionFPDim k i.rep) (h i)

/-- Whether the twist is the identity on the entire algebra object. -/
def TrivialTwist (x : CondensableAlgebraClass k C) (r : RibbonStructure C) : Prop :=
  Quotient.lift (fun A : (condensableAlgebras k C).FullSubcategory =>
    r.θ.hom.app A.obj.X = 𝟙 A.obj.X)
    (by
      rintro A B ⟨e⟩
      let i : A.obj.X ≅ B.obj.X := ((condensableAlgebras k C).ι ⋙ Mon.forget C).mapIso e
      have t : i.hom ≫ r.θ.hom.app B.obj.X = r.θ.hom.app A.obj.X ≫ i.hom :=
        r.θ.hom.naturality i.hom
      apply propext
      constructor
      · intro h
        apply (cancel_epi i.hom).mp
        erw [t, h, Category.comp_id, Category.id_comp]
      · intro h
        apply (cancel_mono i.hom).mp
        erw [← t, h, Category.comp_id, Category.id_comp]) x

@[simp] theorem trivialTwist_of {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
    (r : RibbonStructure C) :
    (of h).TrivialTwist r ↔ r.θ.hom.app A = 𝟙 A := Iff.rfl

theorem trivialTwist_map {r : RibbonStructure C} {s : RibbonStructure D}
    (E : LinearBraidedEquivalence k C D)
    (t : TensorCategory.PreservesTwist E.equiv.functor r.θ s.θ)
    (x : CondensableAlgebraClass k C) :
    (E.condensableClasses x).TrivialTwist s ↔ x.TrivialTwist r := by
  refine Quotient.inductionOn x ?_
  intro A
  change s.θ.hom.app (E.equiv.functor.obj A.obj.X) = 𝟙 _ ↔ r.θ.hom.app A.obj.X = 𝟙 _
  exact ⟨fun h => E.equiv.functor.map_injective ((t _).trans
    (h.trans (E.equiv.functor.map_id _).symm)), fun h =>
    (t _).symm.trans ((congrArg E.equiv.functor.map h).trans (E.equiv.functor.map_id _))⟩

end CatLib.CondensableAlgebraClass
