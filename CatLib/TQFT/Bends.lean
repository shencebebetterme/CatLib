module

public import CatLib.TQFT.SignedWord

/-!
# Cups, caps and mates for signed boundaries

The two boundaries `X` and `reverse X` form an exact pairing after evaluation.
We transport the chosen dual along `Word.reversal`, without changing the
ambient category's duality instances.  The snake and sliding identities
below apply to arbitrary coupons between evaluated words.

See EGNO, *Tensor Categories*, §2.10 and §4.7.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.TQFT.Word
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (F : ι → C) (p : PivotalStructure C)
local notation "E" => eval F

/-- Transport the chosen pairing to `⟦X⟧, ⟦reverse X⟧`. -/
@[instance_reducible] def pairing (X : Word ι) : ExactPairing (E X) (E (reverse X)) :=
  exactPairingCongrRight (reversal F p X)

/-- The cup `𝟙 ⟶ ⟦X⟧ ⊗ ⟦reverse X⟧`. -/
def cup (X : Word ι) : 𝟙_ C ⟶ E X ⊗ E (reverse X) :=
  (pairing F p X).coevaluation'

/-- The cap `⟦reverse X⟧ ⊗ ⟦X⟧ ⟶ 𝟙`. -/
def cap (X : Word ι) : E (reverse X) ⊗ E X ⟶ 𝟙_ C :=
  (pairing F p X).evaluation'

/-- Straighten the bend on the original word, from `𝟙 ⊗ X` to `X ⊗ 𝟙`. -/
@[reassoc] theorem snake (X : Word ι) :
    cup F p X ▷ E X ≫ (α_ _ _ _).hom ≫ E X ◁ cap F p X =
      (λ_ (E X)).hom ≫ (ρ_ (E X)).inv :=
  (pairing F p X).evaluation_coevaluation'

/-- Straighten the other bend, from `reverse X ⊗ 𝟙` to `𝟙 ⊗ reverse X`. -/
@[reassoc] theorem snake_reverse (X : Word ι) :
    E (reverse X) ◁ cup F p X ≫ (α_ _ _ _).inv ≫ cap F p X ▷ E (reverse X) =
      (ρ_ (E (reverse X))).hom ≫ (λ_ (E (reverse X))).inv :=
  (pairing F p X).coevaluation_evaluation'

/-- The local dual choice `⟦X⟧ᘁ := ⟦reverse X⟧` used in the mate formula. -/
@[instance_reducible] def reversedDual (X : Word ι) : HasRightDual (E X) where
  rightDual := E (reverse X)
  exact := pairing F p X

variable {X Y Z : Word ι}

/-- Bend the output and input of a coupon to obtain `Y⁺ ⟶ X⁺`. -/
def mate (f : E X ⟶ E Y) : E (reverse Y) ⟶ E (reverse X) :=
  @rightAdjointMate C _ _ _ _ (reversedDual F p X) (reversedDual F p Y) f

/-- Slide `f` past a cup, replacing it by its mate. -/
@[reassoc] theorem slide_cup (f : E X ⟶ E Y) :
    cup F p Y ≫ E Y ◁ mate F p f = cup F p X ≫ f ▷ E (reverse X) :=
  @coevaluation_comp_rightAdjointMate C _ _ _ _ (reversedDual F p X) (reversedDual F p Y) f

/-- Slide `f` past a cap, replacing it by its mate. -/
@[reassoc] theorem slide_cap (f : E X ⟶ E Y) :
    mate F p f ▷ E X ≫ cap F p X = E (reverse Y) ◁ f ≫ cap F p Y :=
  @rightAdjointMate_comp_evaluation C _ _ _ _ (reversedDual F p X) (reversedDual F p Y) f

@[simp] theorem mate_id (X : Word ι) : mate F p (𝟙 (E X)) = 𝟙 (E (reverse X)) :=
  @rightAdjointMate_id C _ _ _ (reversedDual F p X)

theorem mate_comp (f : E X ⟶ E Y) (g : E Y ⟶ E Z) :
    mate F p (f ≫ g) = mate F p g ≫ mate F p f :=
  @comp_rightAdjointMate C _ _ _ _ _ (reversedDual F p X) (reversedDual F p Y)
    (reversedDual F p Z) f g

/-- A bend agrees with the ambient right mate conjugated by the two
word comparisons, `d_Y ≫ fᘁ ≫ d_X⁻¹`. -/
theorem mate_eq (f : E X ⟶ E Y) :
    mate F p f = (reversal F p Y).hom ≫ fᘁ ≫ (reversal F p X).inv := by
  let d := reversal F p X
  let e := reversal F p Y
  have h := slide_cap F p f
  change mate F p f ▷ E X ≫ d.hom ▷ E X ≫ ε_ (E X) (E X)ᘁ =
    E (reverse Y) ◁ f ≫ e.hom ▷ E Y ≫ ε_ (E Y) (E Y)ᘁ at h
  rw [← comp_whiskerRight_assoc, whisker_exchange_assoc,
    ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc] at h
  apply (cancel_mono d.hom).mp
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (cancel_mono (λ_ ((E X)ᘁ : C)).inv).mp
  simpa only [tensorRightHomEquiv_whiskerRight_comp_evaluation] using
    congrArg (tensorRightHomEquiv _ (E X) (E X)ᘁ (𝟙_ C)) h

/-- Bending a coupon twice gives back `f`, with both boundaries transported
along the involution on signed words. -/
@[reassoc] theorem mate_mate (f : E X ⟶ E Y) :
    mate F p (mate F p f) ≫ eqToHom (congrArg E (reverse_reverse Y)) =
      eqToHom (congrArg E (reverse_reverse X)) ≫ f := by
  rw [mate_eq, mate_eq, reversal_reverse, reversal_reverse]
  simp only [PivotalStructure.turn, Iso.trans_hom, Iso.trans_inv, dualIso,
    comp_rightAdjointMate, eqToIso.hom, eqToIso.inv, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]
  have n : p.iso.hom.app (E X) ≫ fᘁᘁ = f ≫ p.iso.hom.app (E Y) :=
    (p.iso.hom.naturality f).symm
  have cancel {A B D : C} (e : A ≅ B) (g : (Bᘁ : C) ⟶ D) :
      e.homᘁ ≫ e.invᘁ ≫ g = g := by
    rw [← Category.assoc, ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id,
      Category.id_comp]
  rw [cancel, cancel]
  change _ ≫ p.iso.hom.app (E X) ≫ (fᘁᘁ) ≫ p.iso.inv.app (E Y) = _
  rw [← Category.assoc (p.iso.hom.app (E X)), n, Category.assoc f,
    p.iso.hom_inv_id_app]
  exact congrArg (fun g => eqToHom (congrArg E (reverse_reverse X)) ≫ g)
    (Category.comp_id f)

end CatLib.TQFT.Word
