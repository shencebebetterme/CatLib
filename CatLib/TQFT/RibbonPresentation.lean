module

public import CatLib.TQFT.Evaluation
public import CatLib.TQFT.RibbonMoves
public import CatLib.TensorCategory.Ribbon.Hierarchy

/-!
# Ribbon structure and evaluation of presented diagrams

Adjoin the ribbon moves to any further relations `S` between diagrams.
The braiding is represented by a positive crossing, with inverse the
negative crossing in the opposite order. A unit change in framing
represents the twist. The resulting quotient is a ribbon category.

See Reshetikhin and Turaev, *Ribbon graphs and their invariants derived
from quantum groups*, and EGNO, *Tensor Categories*, §§8.1 and 8.10.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.TQFT
open Planar RibbonDiagram
universe u v
variable {ι : Type u} {Q : Word ι → Word ι → Type v}
    (S : Rules (RibbonGenerator Q))
set_option backward.isDefEq.respectTransparency false

/-- Impose all crossing and framing moves in addition to `S`. -/
def withRibbon : Rules (RibbonGenerator Q) := fun f g => RibbonMove f g ∨ S f g

/-- Ribbon diagrams with coupons from `Q` and auxiliary relations `S`. -/
abbrev Ribbons := Presented (withRibbon S)

namespace Ribbons

/-- The class `[f]` in the category of ribbon diagrams. -/
abbrev classOf {X Y : Word ι} (f : RibbonDiagram Q X Y) := Presented.ofDiagram (withRibbon S) f

theorem move {X Y : Word ι} {f g : RibbonDiagram Q X Y} (h : RibbonMove f g) :
    classOf S f = classOf S g :=
  (Presented.mk_eq_iff (withRibbon S) _ _).mpr (.extra (.inl h))

/-- The crossing `X ⊗ Y ≅ Y ⊗ X` with its inverse crossing. -/
def crossing (X Y : Ribbons S) : X ⊗ Y ≅ Y ⊗ X where
  hom := classOf S (over X.word Y.word)
  inv := classOf S (under Y.word X.word)
  hom_inv_id := move S (.over_under X.word Y.word)
  inv_hom_id := move S (.under_over Y.word X.word)

instance braided : BraidedCategory (Ribbons S) where
  braiding := crossing S
  braiding_naturality_right := by
    rintro X Y Z ⟨f⟩
    exact move S (.naturality (Planar.id X.word) f)
  braiding_naturality_left := by
    rintro X Y ⟨f⟩ Z
    exact move S (.naturality f (Planar.id Z.word))
  hexagon_forward X Y Z := move S (.hexagon_forward X.word Y.word Z.word)
  hexagon_reverse X Y Z := move S (.hexagon_reverse X.word Y.word Z.word)

/-- In the quotient, the two words `σ₁ σ₂ σ₁` and `σ₂ σ₁ σ₂` agree. -/
theorem braid_relation (X Y Z : Word ι) :
    classOf S (braid121 X Y Z) = classOf S (braid212 X Y Z) :=
  move S (.yang_baxter X Y Z)

theorem twist_inverse (X : Word ι) (m : ℤ) :
    classOf S (twist X m) ≫ classOf S (twist X (-m)) =
      𝟙 (⟨X⟩ : Ribbons S) := by
  refine (move S (.twist_add X m (-m))).symm.trans ?_
  rw [add_neg_cancel]
  exact move S (.twist_zero X)

/-- A signed framing `m` is a natural automorphism, inverted by `-m`. -/
def turns (m : ℤ) : 𝟭 (Ribbons S) ≅ 𝟭 (Ribbons S) :=
  NatIso.ofComponents (fun X => {
    hom := classOf S (twist X.word m)
    inv := classOf S (twist X.word (-m))
    hom_inv_id := twist_inverse S X.word m
    inv_hom_id := by
      have h := twist_inverse S X.word (-m)
      rw [neg_neg] at h
      exact h }) (by
    rintro X Y ⟨f⟩
    exact move S (.twist_naturality f m))

/-- A positive framing change is the twist. Its dual is the same twist
of the reversed signed boundary. -/
def ribbon : RibbonStructure (Ribbons S) where
  θ := turns S 1
  tensor X Y := move S (.balance X.word Y.word)
  ribbon X := move S (.twist_mate X.word 1)

instance ribbonCategory : CatLib.RibbonCategory (Ribbons S) where
  monoidal := inferInstanceAs (MonoidalCategory (Presented (withRibbon S)))
  rigid := inferInstanceAs (RigidCategory (Presented (withRibbon S)))
  braided := braided S
  ribbon := ribbon S

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    (F : ι → C) (r : RibbonStructure C) (a : Assignment F Q)
    (h : ∀ {X Y} {f g : RibbonDiagram Q X Y}, S f g →
      RibbonDiagram.eval F r a f = RibbonDiagram.eval F r a g)

/-- The ribbon evaluation functor. Checking the extra relations `S` suffices
because the planar and ribbon moves already hold in every ribbon target. -/
abbrev evaluate : Ribbons S ⥤ C :=
  Presented.evaluate (withRibbon S) F r.toBraidingTwist.toPivotal
    (assignment F r a) (fun h' => h'.elim (RibbonMove.sound F r a) (fun e => h e))

local notation "G" => evaluate S F r a h

instance evaluateBraided : (G).Braided where
  toMonoidal := Presented.evaluateMonoidal (withRibbon S) F r.toBraidingTwist.toPivotal
    (assignment F r a) (fun h' => h'.elim (RibbonMove.sound F r a) (fun e => h e))
  braided X Y := by
    change 𝟙 _ ≫ (β_ (Word.eval F X.word) (Word.eval F Y.word)).hom =
      (β_ (Word.eval F X.word) (Word.eval F Y.word)).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

/-- Each framed strand is sent to the actual automorphism `θ_X^m`. -/
theorem evaluate_turns (X : Ribbons S) (m : ℤ) :
    (G).map ((turns S m).hom.app X) = (r.framing m).hom.app ((G).obj X) := rfl

/-- In particular the strong braided functor preserves the chosen twist. -/
theorem evaluate_twist (X : Ribbons S) :
    (G).map ((ribbon S).θ.hom.app X) = r.θ.hom.app ((G).obj X) := by
  change (r.framing 1).hom.app ((G).obj X) = _
  rw [r.framing_one]

end Ribbons
end CatLib.TQFT
