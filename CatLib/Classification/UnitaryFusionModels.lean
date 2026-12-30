/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:58:43 +08:00
-/
module

public import CatLib.Classification.UnitaryModels
public import CatLib.Classification.PseudoUnitaryCounts

/-! # Unitary tensor classes without a choice of numbering

For a family stable under linear tensor equivalence the forgetful map to
pseudo-unitary tensor classes is injective. A Hilbert realization of
each pseudo-unitary member makes this map a bijection.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorCategory GradedHilbert
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

universe u v

/-- A unitary fusion category without a choice of simple objects. -/
structure UnitaryFusionModel where
  carrier : Type u
  [category : CategoryTheory.Category.{v} carrier]
  [fusion : UFC carrier]

attribute [instance] UnitaryFusionModel.category UnitaryFusionModel.fusion

namespace UnitaryFusionModel

def toFusionModel (P : UnitaryFusionModel.{u,v}) : FusionModel.{u,v,0} ℂ := ⟨P.carrier⟩

variable (W : FusionModel.{u,v,0} ℂ → Prop)

abbrev Family := {P : UnitaryFusionModel.{u,v} // W P.toFusionModel}

def tensorRelation : Setoid (Family W) :=
  tensorFamilySetoid ℂ (fun P : Family W => P.val.carrier)

theorem tensorRelation_iff (P Q : Family W) :
    (tensorRelation W).r P Q ↔
      ∃ (F : P.val.carrier ⥤ Q.val.carrier) (_ : F.Monoidal), IsUnitaryMonoidalEquivalence F :=
  (tensorFamilySetoid_iff ℂ (fun P : Family W => P.val.carrier) P Q).trans
    isTensorEquivalent_iff_unitary

def count := Nat.card (Quotient (tensorRelation W))

def forget (P : Family W) : {M : FusionModel.{u,v,0} ℂ // W M ∧ IsPseudoUnitary M.carrier} :=
  ⟨P.val.toFusionModel,P.property,Unitary.pseudoUnitary P.val.carrier⟩

def forgetClasses :
    Quotient (tensorRelation W) →
      Quotient (FusionModel.tensorRelation (fun M => W M ∧ IsPseudoUnitary M.carrier)) :=
  Quotient.map (forget W) (fun _ _ e => e)

theorem forget_injective : Function.Injective (forgetClasses W) := by
  intro a b h
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  obtain ⟨b,rfl⟩ := Quotient.exists_rep b
  exact Quotient.sound (Quotient.exact (a := forget W a) (b := forget W b) h)

variable (closed : ∀ {P Q : FusionModel.{u,v,0} ℂ},
    IsTensorEquivalent ℂ P.carrier Q.carrier → W P → W Q)
    (models : ∀ M, W M → IsPseudoUnitary M.carrier → Nonempty (UnitaryModel M.carrier))

def perronEquiv :
    Quotient (tensorRelation W) ≃
      Quotient (FusionModel.tensorRelation (fun M => W M ∧ IsPseudoUnitary M.carrier)) := by
  refine quotientEquivOfCover _ _ (forget W) (fun _ _ => Iff.rfl) ?_
  rintro ⟨M,w,p⟩
  obtain ⟨D,c,U,e⟩ := (UnitaryModel.nonempty_iff_universes.{u,v} M.carrier).mp (models M w p)
  let R : UnitaryFusionModel.{u,v} := ⟨D⟩
  refine ⟨⟨R,closed (P := M) (Q := R.toFusionModel) e.symm w⟩,?_⟩
  obtain ⟨E,m,_,l⟩ := (isTensorEquivalent_iff _ _ _).mp e
  exact ⟨E,l,⟨m⟩⟩

include closed models in
theorem count_eq : count W = FusionModel.pseudoUnitaryCount W :=
  Nat.card_congr (perronEquiv W closed models)

end UnitaryFusionModel
end CatLib
