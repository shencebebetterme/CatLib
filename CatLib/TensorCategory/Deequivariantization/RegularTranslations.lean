/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:22:17 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.InductionTransport
public import CatLib.TensorCategory.Deequivariantization.TwistAction

/-!
# Right translations on the regular algebra

For a finite coherent action on `C`, let `A = Ind(𝟙)` in `Cᴳ`. The endomorphism
`R_g` of `A` with `ev_h ∘ R_g = ev_(h*g)` preserves the algebra structure
and the half-braiding. Thus the restriction of scalars along `R_(g⁻¹)`
defines a monoidal action on right `A`-modules.

See EGNO, *Tensor Categories*, §§4.15 and 8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory CategoricalGroupAction MonObj
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [Finite G] (C : Type*) [Category* C] [CategoricalGroupAction G C]
  [Abelian C] [MonoidalCategory C] [MonoidalGroupAction G C]

local notation "I" => induction G C
local notation "E" => EquivariantObject G C
local notation "A" => regularAlgebra G C
local notation "a" => coinductionAdjunction G C

/-- The identity coordinate determines an equivariant map `Z ⟶ A`. -/
theorem regular_ext {Z : E} {p q : Z ⟶ (A).X}
    (e : p.hom ≫ inductionπ G (𝟙_ C) = q.hom ≫ inductionπ G (𝟙_ C)) : p = q := by
  apply coinduction_ext C (X := 𝟙_ C)
  rw [coinduction_counit]
  exact e

/-- Right-translation of functions, defined by the transpose of `ev_g`. -/
def regularTranslate (g : G) : (A).X ⟶ (A).X :=
  (a).homEquiv (A).X (𝟙_ C) (regularEval C g)

@[reassoc] theorem regularTranslate_counit (g : G) :
    (regularTranslate C g).hom ≫ inductionπ G (𝟙_ C) = regularEval C g := by
  rw [← coinduction_counit]
  exact ((a).homEquiv (A).X (𝟙_ C)).symm_apply_apply _

/-- The action is by right translation, `R_g(f)(h) = f(h*g)`. -/
@[reassoc] theorem regularTranslate_eval (g h : G) :
    (regularTranslate C g).hom ≫ regularEval C h = regularEval C (h*g) := by
  have e := congrArg (translate h (A).X (𝟙_ E)) (regularTranslate_counit C g)
  rw [translate_comp h _ (A).X, translate_hom, translate_regularEval] at e
  exact e

/-- The shift at the unit, followed by `I(T g 𝟙 ≅ 𝟙)`, is right translation. -/
theorem regularTranslate_eq (g : G) :
    regularTranslate C g = inductionShift C g (𝟙_ C) ≫
      (I).map (Functor.OplaxMonoidal.η (act C g)) := by
  apply regular_ext C
  rw [regularTranslate_counit, comp_hom, Category.assoc, ← coinduction_counit,
    induction_map_counit, ← Category.assoc, inductionShift_counit, Category.assoc,
    coinduction_counit]
  rfl

instance regularTranslate_isMonHom (g : G) : IsMonHom (regularTranslate C g) where
  one_hom := by
    apply regular_ext C
    rw [comp_hom, Category.assoc, regularTranslate_counit, regular_one_eval, regular_one_counit]
  mul_hom := by
    apply regular_ext C
    rw [comp_hom, Category.assoc, regularTranslate_counit, regular_mul_eval, comp_hom,
      Category.assoc, regular_mul_counit]
    change _ = ((regularTranslate C g).hom ⊗ₘ (regularTranslate C g).hom) ≫ _ ≫ _
    rw [← Category.assoc, tensorHom_comp_tensorHom, regularTranslate_counit]

variable (G)

/-- Right translations define an action by algebra automorphisms in `Cᴳ`. -/
def regularRightTranslation : G →* End (A) where
  toFun g := End.of ⟨regularTranslate C g⟩
  map_one' := by
    apply End.ext
    apply Mon.Hom.ext
    apply regular_ext C
    change (regularTranslate C (1 : G)).hom ≫ _ = 𝟙 (A).X.obj ≫ _
    rw [regularTranslate_counit, regularEval, translate_one, Category.id_comp]
  map_mul' g h := by
    apply End.ext
    apply Mon.Hom.ext
    apply regular_ext C
    change (regularTranslate C (g*h)).hom ≫ _ = (regularTranslate C h ≫ regularTranslate C g).hom ≫ _
    rw [comp_hom, Category.assoc, regularTranslate_counit, regularTranslate_counit,
      regularTranslate_eval]

local notation "R" => regularRightTranslation G C

/-- The action on modules twists the `Ind(𝟙)`-action along `R_(g⁻¹)`. -/
@[instance_reducible] def regularModuleAction : CategoricalGroupAction G (RightModules (A).X) :=
  GaloisAlgebra.action (A) (R)

variable [RigidCategory C] [MonoidalPreadditive C]

/-- Right translations commute with the central half-braiding of `Ind(𝟙)`. -/
instance regularRightTranslation_central : GaloisAlgebra.IsCentralAction (A) (R) where
  central g X :=
    (centralOfCoordinates C (regularCentral G C) (regularTranslate C g)
      (fun h => centralEval C (h*g)) (regularTranslate_eval C g)).comm X

open scoped CentralMonObj in
/-- The action by right translations preserves the balanced product `M ⊗_A N`. -/
@[instance_reducible] def regularModuleMonoidalAction :
    letI := regularModuleAction G C
    MonoidalGroupAction G (RightModules (A).X) :=
  GaloisAlgebra.monoidalAction (A) (R)

end CatLib.EquivariantObject
