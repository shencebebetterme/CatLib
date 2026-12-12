module

public import CatLib.CategoryTheory.Monoidal.MonoidalStrictification
public import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-!
# Rebracketing tensor words

A bracketed expression is an object of Mathlib's free monoidal category.
Its ordered list of leaves forgets the units and all parentheses. We use
CatLib's right-associated strictification as a common representative,
then use Mac Lane coherence to compare all paths through it.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §§2.8–2.9.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory

namespace CatLib.TensorWord

universe u v w
variable {ι : Type u}
local notation "W" => FreeMonoidalCategory ι

/-- Read the leaves from left to right, so `leaves (X ⊗ Y) = leaves X ++ leaves Y`. -/
def leaves : W → List ι
  | .of a => [a]
  | .unit => []
  | .tensor X Y => leaves X ++ leaves Y

@[simp] theorem leaves_of (a : ι) : leaves (.of a) = [a] := rfl
@[simp] theorem leaves_unit : leaves (𝟙_ W) = [] := rfl
@[simp] theorem leaves_tensor (X Y : W) : leaves (X ⊗ Y) = leaves X ++ leaves Y := rfl

/-- The right-associated word `a₁ ⊗ (⋯ ⊗ (aₙ ⊗ 𝟙))`. -/
abbrev bracket (l : List ι) : W := Strictification.eval (l.map FreeMonoidalCategory.of)

@[simp] theorem leaves_bracket (l : List ι) : leaves (bracket l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change [a] ++ leaves (bracket l) = a :: l
    rw [ih, List.singleton_append]

/-- Concatenation with explicit parentheses, `[x] ⊗ [y] ≅ [x ++ y]`. -/
def appendIso (x y : List ι) : bracket x ⊗ bracket y ≅ bracket (x ++ y) :=
  Strictification.appendIso _ _ ≪≫
    eqToIso (congrArg Strictification.eval List.map_append.symm)

/-- Every parenthesization admits a structural map `X ≅ bracket (leaves X)`. -/
def normalize : (X : W) → X ≅ bracket (leaves X)
  | .of a => (ρ_ (FreeMonoidalCategory.of a)).symm
  | .unit => Iso.refl _
  | .tensor X Y => (normalize X ⊗ᵢ normalize Y) ≪≫ appendIso (leaves X) (leaves Y)

/-- A change of parentheses or insertion of units preserving the ordered leaves. -/
def rebracket {X Y : W} (h : leaves X = leaves Y) : X ≅ Y :=
  normalize X ≪≫ eqToIso (congrArg bracket h) ≪≫ (normalize Y).symm

/-- Structural maps are precisely the changes of parentheses and unit insertions
that preserve `leaves`. -/
theorem leaves_eq {X Y : W} (f : X ⟶ Y) : leaves X = leaves Y := by
  induction f using FreeMonoidalCategory.Hom.inductionOn <;> simp_all

theorem nonempty_hom_iff (X Y : W) : Nonempty (X ⟶ Y) ↔ leaves X = leaves Y :=
  ⟨fun ⟨f⟩ => leaves_eq f, fun h => ⟨(rebracket h).hom⟩⟩

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] (color : ι → C)

/-- Structural transport in an arbitrary monoidal category, `⟦X⟧ ≅ ⟦Y⟧`. -/
def compare {X Y : W} (h : leaves X = leaves Y) :
    FreeMonoidalCategory.projectObj color X ≅ FreeMonoidalCategory.projectObj color Y :=
  (FreeMonoidalCategory.project color).mapIso (rebracket h)

/-- Every formal structural path `f : X ⟶ Y` evaluates to the canonical map. -/
theorem map_eq_compare {X Y : W} (f : X ⟶ Y) (h : leaves X = leaves Y) :
    (FreeMonoidalCategory.project color).map f = (compare color h).hom :=
  congrArg (FreeMonoidalCategory.project color).map (Subsingleton.elim f (rebracket h).hom)

@[simp] theorem compare_refl (X : W) :
    compare color (X := X) (Y := X) rfl = Iso.refl _ := by
  exact Iso.ext ((map_eq_compare color (𝟙 X) rfl).symm.trans (Functor.map_id _ X))

/-- Rebracketing through any intermediate word agrees with a single change
of parentheses, `c(X,Y) ≫ c(Y,Z) = c(X,Z)`. -/
@[reassoc, simp] theorem compare_trans {X Y Z : W}
    (h : leaves X = leaves Y) (g : leaves Y = leaves Z) :
    (compare color h).hom ≫ (compare color g).hom = (compare color (h.trans g)).hom := by
  exact ((FreeMonoidalCategory.project color).map_comp _ _).symm.trans
    (map_eq_compare color ((rebracket h).hom ≫ (rebracket g).hom) (h.trans g))

/-- Coherence for concatenation, with the change of indices along
`(x ++ y) ++ z = x ++ (y ++ z)` exhibited explicitly. -/
theorem append_assoc (x y z : List ι) :
    (appendIso x y).hom ▷ bracket z ≫ (appendIso (x ++ y) z).hom ≫
        eqToHom (congrArg bracket (List.append_assoc x y z)) =
      (α_ (bracket x) (bracket y) (bracket z)).hom ≫
        bracket x ◁ (appendIso y z).hom ≫ (appendIso x (y ++ z)).hom :=
  Subsingleton.elim _ _

theorem append_nil (x : List ι) :
    (appendIso x []).hom ≫ eqToHom (congrArg bracket (List.append_nil x)) =
      (ρ_ (bracket x)).hom := Subsingleton.elim _ _

theorem nil_append (x : List ι) :
    (appendIso [] x).hom = (λ_ (bracket x)).hom := Subsingleton.elim _ _

end CatLib.TensorWord
