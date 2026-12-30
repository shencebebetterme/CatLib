/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:30:11 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Classes
public import CatLib.Classification.Categorifications
public import CatLib.FusionCategory.Grothendieck.MarkedTable

/-! # All tensor classes on the two nonintegral C₃ rows -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification
open CategoryTheory FusionMultiplicity
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable (s : Branch)

open FusionTable TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A direct test on the based ring. The inverse direction transports
the model's numberings along an arbitrary linear tensor equivalence. -/
theorem represents_iff_model {C : Type*} [Category* C] [FusionCategory ℂ C] :
    (row s).Represents C ↔ ∃ σ : ℂ ≃+* ℂ, IsTensorEquivalent ℂ C (Galois.Space s σ) := by
  constructor
  · intro h
    obtain ⟨e,w⟩ := h.numbering
    exact recognize s e w
  · rintro ⟨σ,h⟩
    obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff _ _ _).mp h.symm
    exact ⟨(row s).table_laws.mapMarking (k := ℂ) (C := Galois.Space s σ) (D := C)
      (Galois.realization s σ).identification E⟩

/-- The first bit chooses the multiplicity, three or six. -/
def branch (b : Bool) : Branch := if b then .six else .three

def entry (b : Bool) : Entry := .ofLaws (row (branch b)).table_laws

theorem separated : Entry.Separated entry := by
  intro i j e
  have q : row (branch i) = row (branch j) := RankFour.Model.eq_of_table_isomorphic e
  cases i <;> cases j <;> cases q <;> rfl

/-- No numbering or choice of branch forms part of the category data. -/
abbrev familyRel := FusionModel.tensorRelation.{1,0} (Entry.Supported entry)

/-- Branch, mixed phase and loop distinguish the classes in the union. -/
def familyClasses : Quotient familyRel ≃ Bool × Bool × Bool :=
  (Entry.tensorClasses entry separated (W := Entry.Supported entry)
    (fun _ => Iff.rfl)).trans ((Equiv.sigmaCongrRight (fun b => tensorClasses (branch b))).trans
      (Equiv.sigmaEquivProd Bool (Bool × Bool)))

theorem family_card : Nat.card (Quotient familyRel) = 8 := by
  rw [Nat.card_congr familyClasses]
  simp

end CatLib.IzumiXu.Classification
