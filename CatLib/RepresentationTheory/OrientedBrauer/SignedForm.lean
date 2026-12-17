/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:51:14 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.DeligneGL

/-! # Nondegenerate forms of a prescribed symmetry and dimension

Record a form as an isomorphism to a chosen right dual. The symmetry
condition and isometry relation refer only to the induced bilinear
pairing. In particular the choice of a dual does not enter the
definition of the isometry classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : Type*} [CommRing k]

/-- An object of dimension t with a nondegenerate form of sign s.
The choices s = 1 and s = -1 give the symmetric and skew cases. -/
structure SignedForm (t s : k) (D : Type*) [Category* D] [MonoidalCategory D]
    [SymmetricCategory D] [Preadditive D] [Linear k D] where
  X : D
  Y : D
  [pair : ExactPairing X Y]
  self : X ≅ Y
  dimension : crossingClosure X Y = t • 𝟙 (𝟙_ D)
  symmetry : (β_ X X).hom ≫ (self.hom ⊗ₘ 𝟙 X) ≫ ε_ X Y =
    s • ((self.hom ⊗ₘ 𝟙 X) ≫ ε_ X Y)

attribute [instance] SignedForm.pair

namespace SignedForm
variable {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    [Preadditive D] [Linear k D] {t s : k} (P Q : SignedForm t s D)

/-- The underlying nondegenerate pairing. -/
def bilinear : P.X ⊗ P.X ⟶ 𝟙_ D :=
  (P.self.hom ⊗ₘ 𝟙 P.X) ≫ ε_ P.X P.Y

/-- Isometry means literal preservation of the pairing. -/
def Isometry (i : P.X ≅ Q.X) : Prop := (i.hom ⊗ₘ i.hom) ≫ Q.bilinear = P.bilinear

/-- Isometry of signed forms. -/
def isometry (t s : k) (D : Type*) [Category* D] [MonoidalCategory D]
    [SymmetricCategory D] [Preadditive D] [Linear k D] : Setoid (SignedForm t s D) where
  r P Q := ∃ i, P.Isometry Q i
  iseqv := by
    constructor
    · intro P
      exact ⟨Iso.refl _, by simp [Isometry]⟩
    · rintro P Q ⟨i,h⟩
      refine ⟨i.symm, ?_⟩
      unfold Isometry at *
      rw [← h, ← Category.assoc, tensorHom_comp_tensorHom]
      simp
    · rintro P Q R ⟨i,h⟩ ⟨j,g⟩
      refine ⟨i ≪≫ j, ?_⟩
      unfold Isometry at *
      rw [Iso.trans_hom, ← tensorHom_comp_tensorHom, Category.assoc, g, h]

/-- A form-preserving isomorphism intertwines the two self-duality
maps when its action on the duals is the inverse transpose. -/
theorem intertwine (i : P.X ≅ Q.X) (hi : P.Isometry Q i) (j : P.Y ≅ Q.Y)
    (ev : (j.hom ⊗ₘ i.hom) ≫ ε_ Q.X Q.Y = ε_ P.X P.Y) :
    P.self.hom ≫ j.hom = i.hom ≫ Q.self.hom := by
  unfold Isometry bilinear at hi
  rw [← ev, ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id,
    ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp] at hi
  have eq (f : P.X ⟶ Q.Y) :
      (f ⊗ₘ 𝟙 Q.X) ≫ ε_ Q.X Q.Y =
        (P.X ◁ i.inv) ≫ (f ⊗ₘ i.hom) ≫ ε_ Q.X Q.Y := by
    rw [← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom, i.inv_hom_id,
      Category.id_comp]
  have currying (f : P.X ⟶ Q.Y) :
      tensorRightHomEquiv P.X Q.X Q.Y (𝟙_ D) ((f ⊗ₘ 𝟙 Q.X) ≫ ε_ Q.X Q.Y) =
        f ≫ (λ_ Q.Y).inv := by
    rw [tensorHom_id]
    simp [tensorRightHomEquiv]
    rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc, ExactPairing.coevaluation_evaluation]
    simp
  apply (cancel_mono (λ_ Q.Y).inv).mp
  rw [← currying, ← currying, eq, eq (i.hom ≫ Q.self.hom), hi]

end SignedForm
end CatLib.OrientedBrauer
