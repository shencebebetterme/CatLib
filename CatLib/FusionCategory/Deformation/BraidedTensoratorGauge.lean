/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:53:21 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.BraidedTensorator
public import CatLib.FusionCategory.Finiteness.Tensorators

/-! # Gauge classes of braided tensorator solutions

The allowed gauges are natural automorphisms of the fixed underlying
functor. Their orbits use exactly the ordinary tensorator gauge relation.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] (k : Type*) [Field k]

section

variable [MonoidalCategory C] [MonoidalCategory D]
    [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
    [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D)

/-- A solution has no chosen unit comparison or extra coherence data. -/
abbrev BraidedSolution := {t : TwoCochain F // IsBraidedTensorator k F t}

namespace BraidedSolution
variable (u : Nonempty (𝟙_ D ≅ F.obj (𝟙_ C)))

def ofStructure (m : F.Braided) : BraidedSolution k F :=
  ⟨_,(braidedTensorator_iff k F u _).mp ⟨m,rfl⟩⟩

@[instance_reducible] def structureOf (x : BraidedSolution k F) : F.Braided :=
  ((braidedTensorator_iff k F u _).mpr x.property).choose

theorem structureOf_spec (x : BraidedSolution k F) :
    tensorator F (structureOf k F u x).toMonoidal = x.val :=
  ((braidedTensorator_iff k F u _).mpr x.property).choose_spec

def toTensorator (x : BraidedSolution k F) : TensoratorSpace F :=
  ⟨x.val, (tensorator_iff k F u _).mpr ⟨x.property.1, x.property.2.1⟩⟩

/-- Orbit relation for changes of basis by natural automorphisms. -/
def gaugeSetoid : Setoid (BraidedSolution k F) :=
  Setoid.comap (toTensorator k F u) (TensoratorSpace.gaugeSetoid F)

theorem gauge_iff (x y : BraidedSolution k F) :
    (gaugeSetoid k F u).r x y ↔ ∃ i : F ≅ F, Compatible x.val y.val i := Iff.rfl

theorem gauge_iff_changeBasis (x y : BraidedSolution k F) :
    (gaugeSetoid k F u).r x y ↔
      ∃ g : (End F)ˣ, TensoratorSpace.changeBasis (toTensorator k F u y) g =
        toTensorator k F u x :=
  TensoratorSpace.gauge_iff _ _

theorem gauge_iff_isMonoidal (x y : BraidedSolution k F) (m n : F.Braided)
    (a : tensorator F m.toMonoidal = x.val) (b : tensorator F n.toMonoidal = y.val) :
    (gaugeSetoid k F u).r x y ↔
      ∃ i : F ≅ F, @NatTrans.IsMonoidal _ _ _ _ _ _ F F i.hom m.toLaxMonoidal n.toLaxMonoidal := by
  rw [gauge_iff, ← a, ← b]
  exact exists_congr fun i => ⟨fun h =>
    Compatible.isMonoidal (m := m.toMonoidal) (n := n.toMonoidal) (e := i) h,
    fun h X Y => @NatTrans.IsMonoidal.tensor _ _ _ _ _ _ F F i.hom
      m.toLaxMonoidal n.toLaxMonoidal h X Y⟩

/-- Forgetting the crossing equation is injective on solution classes. -/
def embedding : Quotient (gaugeSetoid k F u) ↪ Quotient (TensoratorSpace.gaugeSetoid F) where
  toFun := Quotient.map (toTensorator k F u) (fun _ _ h => h)
  inj' x y := Quotient.inductionOn₂ x y fun a b h =>
    Quotient.sound (Quotient.exact (s := TensoratorSpace.gaugeSetoid F)
      (a := toTensorator k F u a) (b := toTensorator k F u b) h)

end BraidedSolution
end

variable [IsAlgClosed k] [CharZero k]
    [MultifusionCategory k C] [BraidedCategory C]
    [MonoidalCategory D] [BraidedCategory D] [Preadditive D] [MonoidalPreadditive D]
    [Linear k D] [MonoidalLinear k D] [∀ X Y : D, Module.Finite k (X ⟶ Y)]
    (F : C ⥤ D) [F.Additive] [F.Linear k]

theorem finite_braided_solutions (u : Nonempty (𝟙_ D ≅ F.obj (𝟙_ C))) :
    Finite (Quotient (BraidedSolution.gaugeSetoid k F u)) := by
  have := finite_tensorator_classes k F
  exact Finite.of_injective _ (BraidedSolution.embedding k F u).injective

end CatLib.DavydovYetter
