/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:28:36 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Loops

/-! # Symmetry on loops without unit normalization

The first hexagon makes the crossing on the pair of units idempotent
up to isomorphism. Being an equivalence, it is then isomorphic to the
identity. We transport the pseudonatural transformation along this
single comparison and apply the normalized interchange calculation.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Loop
section
omit [Strict B]

/-- An idempotent equivalence is isomorphic to the identity by
cancelling one copy of the equivalence on the left. -/
def idempotentEquivalence {X : B} (e : Bicategory.Equivalence X X)
    (i : e.hom ≅ e.hom ≫ e.hom) : e.hom ≅ 𝟙 X :=
  (λ_ e.hom).symm ≪≫ whiskerRightIso e.counit.symm e.hom ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso e.inv i.symm ≪≫ e.counit

variable {D : Type*} [Bicategory D] {F H : D ⥤ᵖ B}
    (t : Pseudofunctor.StrongTrans F H)
    (u : ∀ X : D, F.obj X ⟶ H.obj X) (i : ∀ X : D, t.app X ≅ u X)

set_option maxHeartbeats 1000000 in
/-- Replace the components of a strong transformation along isomorphisms.
The square at `f` is conjugated by `F(f) ◁ i(Y)⁻¹` and `i(X) ▷ H(f)`. -/
def replace : Pseudofunctor.StrongTrans F H where
  app := u
  naturality {X Y} f := whiskerLeftIso (F.map f) (i Y).symm ≪≫ t.naturality f ≪≫
    whiskerRightIso (i X) (H.map f)
  naturality_naturality {X Y f g} η := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [← whisker_exchange_assoc, t.naturality_naturality_assoc, whisker_exchange]
  naturality_id X := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [← whisker_exchange (i X).hom, t.naturality_id_assoc,
      whisker_exchange_assoc (F.mapId X).hom]
    simp
  naturality_comp {X Y Z} f g := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [← whisker_exchange (i X).hom, t.naturality_comp_assoc,
      whisker_exchange_assoc (F.mapComp f g).hom]
    calc
      _ = (F.mapComp f g).hom ▷ u Z ⊗≫ F.map f ◁ F.map g ◁ (i Z).inv ⊗≫
          F.map f ◁ (t.naturality g).hom ⊗≫ F.map f ◁ ((i Y).hom ≫ (i Y).inv) ▷ H.map g ⊗≫
          (t.naturality f).hom ▷ H.map g ⊗≫ (i X).hom ▷ H.map f ▷ H.map g ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        bicategory
      _ = _ := by bicategory

variable (P : D) (v : F.obj P ⟶ H.obj P) (j : t.app P ≅ v)

/-- Change a single component and keep its comparison at every object. -/
def changeAt (X : D) : Σ w : F.obj X ⟶ H.obj X, t.app X ≅ w := by
  classical
  exact if h : P = X then h ▸ (⟨v,j⟩ : Σ w : F.obj P ⟶ H.obj P, t.app P ≅ w)
    else ⟨t.app X, Iso.refl _⟩

/-- Change the component at `P` to `v` by an invertible 2-cell `j`. -/
def replaceAt : Pseudofunctor.StrongTrans F H :=
  replace t (fun X => (changeAt t P v j X).1) (fun X => (changeAt t P v j X).2)

@[simp] theorem replaceAt_app : (replaceAt t P v j).app P = v := by
  change (changeAt t P v j P).1 = v
  simp [changeAt]

open scoped Pseudofunctor.StrongTrans

/-- The replacement is isomorphic to the initial transformation by
a modification with components `i(X)`. -/
def replaceIso : Iso (C := F ⟶ H) t (replace t u i) :=
  Pseudofunctor.StrongTrans.isoMk (η := t) (θ := replace t u i) i fun {X Y} f => by
    change F.map f ◁ (i Y).hom ≫ F.map f ◁ (i Y).inv ≫ (t.naturality f).hom ≫
      (i X).hom ▷ H.map f = _
    rw [whiskerLeft_hom_inv_assoc]

/-- The modification for a single changed component is invertible. -/
def replaceAtIso : Iso (C := F ⟶ H) t (replaceAt t P v j) :=
  replaceIso t (fun X => (changeAt t P v j X).1) (fun X => (changeAt t P v j X).2)

end
end Loop

namespace Braiding
open Crossing
variable (b : Braiding G)
local notation "I" => MonoidStructure.unit G

/-- The unit crossing is idempotent by the expansion `I|II`. -/
def unitIdempotent :
    b.braid.atPair I I ≅ b.braid.atPair I I ≫ b.braid.atPair I I :=
  rebase (b.hex.R I I I) (G.left_obj (G.obj I I)) (G.right_obj (G.obj I I))
    (wire_cross rfl (G.left_obj I)) (by
      unfold expandR
      apply start_drop
      apply wire_comp (G.right_obj _) (G.right_obj _) (G.right_obj _)
      · exact slide_transport (G.map_right _)
      · apply start_drop
        apply finish_drop
        exact slide_transport (G.map_left _))

/-- The component at the pair of units is isomorphic to the identity. -/
def unitIso : b.braid.atPair I I ≅ 𝟙 (G.obj I I) :=
  Loop.idempotentEquivalence (b.component I I) b.unitIdempotent

/-- Normalizing at the pair of units only requires a change of the
pseudonatural crossing. We do not need a new hexagon on it. -/
def normalizedCrossing : Crossing G :=
  Loop.replaceAt b.braid (I,I) (𝟙 (G.obj I I)) b.unitIso

@[simp] theorem normalizedCrossing_unit :
    b.normalizedCrossing.atPair I I = 𝟙 (G.obj I I) :=
  Loop.replaceAt_app b.braid (I,I) (𝟙 (G.obj I I)) b.unitIso

include b in
/-- The two successive Eckmann–Hilton crossings cancel for any braiding. -/
theorem loop_symmetry_of_braiding (f g : I ⟶ I) :
    (G.unitTensor.crossing f g).hom ≫ (G.unitTensor.crossing g f).hom = 𝟙 (f ≫ g) :=
  b.normalizedCrossing.loop_symmetry b.normalizedCrossing_unit f g

/-- The loops of any braided Gray monoid are symmetric monoidal. -/
@[instance_reducible] def symmetricLoopsOfBraiding : SymmetricCategory (EndMonoidal I) :=
  b.normalizedCrossing.symmetricLoops b.normalizedCrossing_unit

/-- No change in the original braiding on loops is made. -/
theorem symmetricLoopsOfBraiding_braided :
    b.symmetricLoopsOfBraiding.toBraidedCategory = G.braided := rfl

end Braiding
end CatLib.TwoCategory.Gray
