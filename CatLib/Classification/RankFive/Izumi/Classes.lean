/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:01:25 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Orbit
public import CatLib.Classification.RankFour.IzumiXu.Classes
public import CatLib.FusionCategory.Grothendieck.RealizationResize

/-! # The four unmarked tensor classes of the rank-five Izumi–Xu rule

An explicit conjugate of the original equivariantization realizes each
pair of signs. Reduction along the intrinsic central involution gives
a bijection with the multiplicity-six rank-four classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open CategoryTheory CyclicTwo CategoricalGroupAction TensorCategory
open FusionTable IzumiXu
open scoped IzumiXu.Action
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

universe u v
local notation "Laws" => RankFive.table_laws Model.izumiEquivariantization
local notation "X" => IzumiXu.Reflection.realization

abbrev tensorRel := Realization.tensorSetoid.{u,v,0} ℂ Laws

/-- The model indexed by the two conjugate choices of the primitive
cube root and of the dimension root, in prescribed universes. -/
def representative (b : Bool × Bool) : Realization.{u,v} ℂ Laws :=
  Realization.resize.{u,v} ((X).conjugate (Galois.automorphism .six b))

theorem tensor_realization (P : Realization.{u,v} ℂ Laws) :
    ∃! b : Bool × Bool, tensorRel.r (representative b) P := by
  obtain ⟨b,hb,h⟩ := exists_unique P.table_eq
  simp only [Realization.tensorSetoid_iff]
  exact ⟨b,(Realization.resize_equivalent _).trans hb,fun c g =>
    h c ((Realization.resize_equivalent _).symm.trans g)⟩

theorem tensor_classified :
    ClassifiedBy tensorRel.{u,v} (fun P => (tensor_realization P).choose) (fun _ => True) :=
  ClassifiedBy.ofModels representative tensor_realization

def tensorClasses : Quotient tensorRel.{u,v} ≃ Bool × Bool :=
  tensor_classified.labelsEquiv

@[simp] theorem tensorClasses_representative (b : Bool × Bool) :
    tensorClasses.{u,v} (Quotient.mk tensorRel (representative b)) = b :=
  ((tensor_realization (representative b)).choose_spec.2 b (tensorRel.refl _)).symm

theorem tensor_card : Nat.card (Quotient tensorRel.{u,v}) = 4 :=
  (Nat.card_congr tensorClasses).trans (by simp)

/-- Reduction to the unmarked near-group category. -/
def reductionEquiv : Quotient tensorRel.{u,v} ≃ Quotient (Galois.tensorRel .six) :=
  tensorClasses.trans (Classification.tensorClasses .six).symm

@[simp] theorem reductionEquiv_representative (b : Bool × Bool) :
    reductionEquiv.{u,v} (Quotient.mk tensorRel (representative b)) = Galois.four .six b := by
  apply (Classification.tensorClasses .six).injective
  rw [reductionEquiv,Equiv.trans_apply,Equiv.apply_symm_apply,
    Classification.tensorClasses_four,tensorClasses_representative]

/-- The quotient bijection is characterized by the actual categorical
construction, independently of the choice of a lift of inversion. -/
theorem reductionEquiv_iff (P : Realization.{u,v} ℂ Laws)
    (Q : Realization.{1,0} ℂ (row .six).table_laws)
    [CategoricalGroupAction Two Q.C] [TensorGroupAction ℂ Two Q.C]
    (t : ∀ i : SimpleClass Q.C,
      SimpleClass.mapEquivalence (act Q.C flip) i = fusionDualClass ℂ i) :
    reductionEquiv (Quotient.mk tensorRel P) = Quotient.mk (Galois.tensorRel .six) Q ↔
      IsTensorEquivalent ℂ P.C (EquivariantObject Two Q.C) := by
  obtain ⟨b,hb,_⟩ := Classification.tensor_realization .six Q
  have q : Galois.four .six b = Quotient.mk (Galois.tensorRel .six) Q := Quotient.sound hb
  have f := equivariant_fixed (Galois.automorphism .six b)
    ((Realization.tensorSetoid_iff _ _).mp hb).symm t
  have u : IsTensorEquivalent ℂ (representative.{u,v} b).C (EquivariantObject Two Q.C) :=
    (Realization.resize_equivalent _).trans ((conjugate_fixed _).trans f.equivariantization.symm)
  rw [← q,← reductionEquiv_representative.{u,v},reductionEquiv.injective.eq_iff,
    Quotient.eq,Realization.tensorSetoid_iff]
  exact ⟨fun h => h.trans u,fun h => h.trans u.symm⟩

end CatLib.RankFive.Izumi
