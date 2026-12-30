/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Module.BimoduleReverse
public import CatLib.TensorCategory.InternalHom
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
public import Mathlib.CategoryTheory.Monoidal.Linear
public import CatLib.CategoryTheory.Monoidal.Duality.MonoidalFunctors
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section
universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Limits Functor.LaxLeftLinear Functor.LaxRightLinear

attribute [local instance] Abelian.hasFiniteBiproducts

namespace MonoidalCategory

attribute [local instance] leftDualMonoidal rightDualMonoidal

section Opposite

attribute [local instance] endofunctorMonoidalCategory

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]

/-- The *opposite module category* of a right `C`-module category `M`: `Mᵒᵖ` with the left action
`X ⊙ₗ op m := op (m ⊙ᵣ ᘁX)`, through the left dual functor `C ⥤ (Cᵒᵖ)ᴹᵒᵖ`. Its associativity
constraint comes from the canonical isomorphisms `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX` (Mathlib's
`leftDualTensorIso`), with the monoidal structure supplied by `leftDualMonoidal`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered (prose).
Catalogue: rt-def-opposite-module-category. -/
@[instance_reducible]
def MonoidalRightAction.leftActionOnOpposite [LeftRigidCategory C]
    [MonoidalRightAction C M] :
    MonoidalLeftAction C Mᵒᵖ :=
  letI := MonoidalRightAction.oppositeRightAction (C := C) (D := M)
  letI := MonoidalLeftAction.monoidalOppositeLeftAction (C := Cᵒᵖ) (D := Mᵒᵖ)
  actionOfMonoidalFunctorToEndofunctorMop (leftDualFunctor C ⋙ curriedActionMop (Cᵒᵖ)ᴹᵒᵖ Mᵒᵖ)

/-- The *opposite module category* of a left `C`-module category `N`: `Nᵒᵖ` with the right action
`op n ⊙ᵣ X := op (Xᘁ ⊙ₗ n)`, through `rightDualMonoidal`, whose tensorator is given by
the canonical isomorphisms `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` (Mathlib's `rightDualTensorIso`).

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered (prose).
Catalogue: rt-def-opposite-module-category. -/
@[instance_reducible]
def MonoidalLeftAction.rightActionOnOpposite [RightRigidCategory C]
    [MonoidalLeftAction C M] :
    MonoidalRightAction C Mᵒᵖ :=
  letI := MonoidalLeftAction.oppositeLeftAction (C := C) (D := M)
  letI := MonoidalRightAction.monoidalOppositeRightAction (C := Cᵒᵖ) (D := Mᵒᵖ)
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (rightDualFunctor C ⋙ MonoidalRightAction.curriedAction (Cᵒᵖ)ᴹᵒᵖ Mᵒᵖ)

end Opposite

end MonoidalCategory

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (D : Type u₃) [Category.{v₃} D]
  [MonoidalCategory D] (M : Type u₂) [Category.{v₂} M]

namespace MonoidalCategory

attribute [local instance] leftDualMonoidal rightDualMonoidal in
open CatLib CatLib.BimoduleCategory in
/-- The *opposite bimodule category*: for a `(C, D)`-bimodule `M`, `Mᵒᵖ` is a `(D, C)`-bimodule,
with the left `D`-action `d ⊙ₗ op m = op (m ⊙ᵣ ᘁd)` of `leftActionOnOpposite`, the right
`C`-action `op m ⊙ᵣ c = op (cᘁ ⊙ₗ m)` of `rightActionOnOpposite`, and middle associator
`(d ⊙ₗ op m) ⊙ᵣ c ≅ d ⊙ₗ (op m ⊙ᵣ c)` the opposite of `M`'s middle associator at `(cᘁ, m, ᘁd)`.
Naturality comes from the three squares of `M`. The two pentagons interchange when
passing to the opposite category, and both triangles follow from them.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered (prose).
Catalogue: rt-def-opposite-module-category. -/
@[instance_reducible]
noncomputable def _root_.CatLib.BimoduleCategory.opposite [RightRigidCategory C]
    [LeftRigidCategory D] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleCategory C D M] :
    letI := MonoidalRightAction.leftActionOnOpposite D M
    letI := MonoidalLeftAction.rightActionOnOpposite C M
    BimoduleCategory D C Mᵒᵖ :=
  letI := MonoidalRightAction.leftActionOnOpposite D M
  letI := MonoidalLeftAction.rightActionOnOpposite C M
  ofMiddleAssoc (fun d m c => (middleAssocIso (cᘁ : C) m.unop (ᘁd : D)).op)
    (middle_naturality_of_separate (C := D) (D := C) (M := Mᵒᵖ)
      (fun d m c => (middleAssocIso (cᘁ : C) m.unop (ᘁd : D)).op)
      (fun f m c => Quiver.Hom.unop_inj (middle_naturality_right (cᘁ : C) m.unop (ᘁf)).symm)
      (fun d {_ _} g c =>
        Quiver.Hom.unop_inj (middle_naturality_mid (cᘁ : C) g.unop (ᘁd : D)).symm)
      (fun d m {_ _} h => Quiver.Hom.unop_inj (middle_naturality_left (hᘁ) m.unop (ᘁd : D)).symm))
    (fun a a' m b => by
      have key : ∀ {z : D} (e : (ᘁa' : D) ⊗ (ᘁa : D) ⟶ z),
          ((αᵣ ((bᘁ : C) ⊙ₗ m.unop) (ᘁa' : D) (ᘁa : D)).inv ≫ ((bᘁ : C) ⊙ₗ m.unop) ⊴ᵣ e) ≫
              (middleAssocIso (bᘁ : C) m.unop z).hom =
            ((middleAssocIso (bᘁ : C) m.unop (ᘁa' : D)).hom ⊵ᵣ (ᘁa : D) ≫
              (middleAssocIso (bᘁ : C) (m.unop ⊙ᵣ (ᘁa' : D)) (ᘁa : D)).hom) ≫
                (bᘁ : C) ⊴ₗ ((αᵣ m.unop (ᘁa' : D) (ᘁa : D)).inv ≫ m.unop ⊴ᵣ e) := by
        intro z e
        simp only [Category.assoc]
        rw [middle_naturality_right, MonoidalLeftAction.actionHomRight_comp]
        simp only [← Category.assoc]
        congr 1
        rw [Iso.inv_comp_eq, ← cancel_mono ((bᘁ : C) ⊴ₗ (αᵣ m.unop (ᘁa' : D) (ᘁa : D)).hom),
          pentagon_right]
        simp only [Category.assoc, MonoidalLeftAction.actionHomRight_inv_hom, Category.comp_id]
      exact (Quiver.Hom.unop_inj
        (key (Functor.OplaxMonoidal.δ (leftDualFunctor D) a a').unmop.unop)).symm)
    (fun a m b b' => by
      have key : ∀ {z : C} (e : (b'ᘁ : C) ⊗ (bᘁ : C) ⟶ z),
          ((αₗ (b'ᘁ : C) (bᘁ : C) m.unop).inv ≫ e ⊵ₗ m.unop) ⊵ᵣ (ᘁa : D) ≫
              (middleAssocIso z m.unop (ᘁa : D)).hom =
            ((middleAssocIso (b'ᘁ : C) ((bᘁ : C) ⊙ₗ m.unop) (ᘁa : D)).hom ≫
              (b'ᘁ : C) ⊴ₗ (middleAssocIso (bᘁ : C) m.unop (ᘁa : D)).hom) ≫
                (αₗ (b'ᘁ : C) (bᘁ : C) (m.unop ⊙ᵣ (ᘁa : D))).inv ≫
                  e ⊵ₗ (m.unop ⊙ᵣ (ᘁa : D)) := by
        intro z e
        simp only [Category.assoc]
        rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, middle_naturality_left]
        simp only [← Category.assoc]
        congr 1
        rw [Iso.eq_comp_inv, Category.assoc, ← pentagon_left,
          MonoidalRightAction.inv_hom_actionHomLeft_assoc]
      exact Quiver.Hom.unop_inj
        (key (Functor.OplaxMonoidal.δ (rightDualFunctor C) b b').unmop.unop))

variable {C M} in
open scoped Classical in
/-- The *internal Hom* of two objects `m` and `n` of a category `M` on which the monoidal
category `C` acts from the left: an object of `C` that represents the contravariant functor
`X ↦ Hom_M(X ⊙ₗ m, n)` from `C` to sets.  It is the object of a chosen
`CatLib.TensorCategory.InternalHom C m n`, so it comes with bijections `Hom_C(X, internalHom m n) ≃
Hom_M(X ⊙ₗ m, n)` natural in `X`, and every object with such bijections is isomorphic to it.
For a multifusion category over an algebraically closed field acting bilinearly on a category
with finite-dimensional spaces of morphisms such an object exists for all `m` and `n`.

See more: standard textbooks
Convention: the chosen representing object, unique up to isomorphism; `C` is any monoidal category acting on any category, the source's fusion category and module category being the case where it exists for all `m`, `n`. Where none exists, outside the source's setting, the value is the unit object. -/
noncomputable def MonoidalLeftAction.internalHom [MonoidalLeftAction C M] (m n : M) : C :=
  if h : Nonempty (CatLib.TensorCategory.InternalHom C m n) then h.some.obj else 𝟙_ C

end MonoidalCategory

variable {C} in
/-- The *canonical algebra* of a tensor functor `T : E ⥤ C` with a right adjoint `I`: the algebra
`A = I(𝟙)` in `E` (the right adjoint is lax monoidal), representing `Z ↦ Hom_C(T Z, 𝟙)`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Remark 3.9.
Catalogue: rt-con-canonical-algebra-representing-tensor-functor-fusion-categor. -/
noncomputable def Functor.canonicalAlgebra {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    (T : E ⥤ C) [T.Monoidal] [T.IsLeftAdjoint] : Mon E :=
  letI := (Adjunction.ofIsLeftAdjoint T).rightAdjointLaxMonoidal
  T.rightAdjoint.mapMon.obj (Mon.trivial C)

namespace Functor

open MonoidalOpposite CatLib
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {C} {M} {N : Type u₃} [Category.{v₃} N] {P : Type*} [Category P]

/-- The identity functor is a `C`-module functor, with identity lineator: the unit object of
`Fun_C(M, M)`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
instance LeftLinear.id [MonoidalLeftAction C M] : (𝟭 M).LeftLinear C :=
  (ModuleFunctor.id C M).linear

/-- The composite of `C`-module functors is a `C`-module functor, with lineator
`c ⊙ₗ G (F m) ⟶ G (c ⊙ₗ F m) ⟶ G (F (c ⊙ₗ m))`: the tensor product of `Fun_C(M, M)`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
instance LeftLinear.comp [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [MonoidalLeftAction C P] (F : M ⥤ N) (G : N ⥤ P) [F.LeftLinear C] [G.LeftLinear C] :
    (F ⋙ G).LeftLinear C :=
  (ModuleFunctor.comp (C := C) ⟨F⟩ ⟨G⟩).linear

/-- The lineator of a composite of `C`-module functors: `μ_{F ⋙ G} = μ_G ≫ G(μ_F)`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
@[simp]
lemma LeftLinear.comp_μₗ [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [MonoidalLeftAction C P] (F : M ⥤ N) (G : N ⥤ P) [F.LeftLinear C] [G.LeftLinear C] (c : C)
    (m : M) : μₗ (F ⋙ G) c m = μₗ G c (F.obj m) ≫ G.map (μₗ F c m) :=
  rfl

/-- The lineator of the identity functor is the identity.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21).
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
@[simp]
lemma LeftLinear.id_μₗ [MonoidalLeftAction C M] (c : C) (m : M) : μₗ (𝟭 M) c m = 𝟙 _ :=
  rfl

/-- The identity functor is a right `C`-module functor, with identity lineator: the unit object
of `C*_M = Fun(M, M)_C`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
instance RightLinear.id [MonoidalRightAction C M] : (𝟭 M).RightLinear C :=
  (ModuleFunctor.id Cᴹᵒᵖ M).toRightLinear

/-- The composite of right `C`-module functors is a right `C`-module functor, with lineator
`G (F m) ⊙ᵣ c ⟶ G (F m ⊙ᵣ c) ⟶ G (F (m ⊙ᵣ c))`: the tensor product of `C*_M`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
instance RightLinear.comp [MonoidalRightAction C M] [MonoidalRightAction C N]
    [MonoidalRightAction C P] (F : M ⥤ N) (G : N ⥤ P) [F.RightLinear C] [G.RightLinear C] :
    (F ⋙ G).RightLinear C :=
  ((ModuleFunctor.ofRightLinear C F).comp
    (ModuleFunctor.ofRightLinear C G)).toRightLinear

/-- The lineator of a composite of right `C`-module functors: `μ_{F ⋙ G} = μ_G ≫ G(μ_F)`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
@[simp]
lemma RightLinear.comp_μᵣ [MonoidalRightAction C M] [MonoidalRightAction C N]
    [MonoidalRightAction C P] (F : M ⥤ N) (G : N ⥤ P) [F.RightLinear C] [G.RightLinear C]
    (m : M) (c : C) : μᵣ (F ⋙ G) m c = μᵣ G (F.obj m) c ≫ G.map (μᵣ F m c) :=
  rfl

/-- The lineator of the identity functor is the identity.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
@[simp]
lemma RightLinear.id_μᵣ [MonoidalRightAction C M] (m : M) (c : C) : μᵣ (𝟭 M) m c = 𝟙 _ :=
  rfl

end Functor

end CategoryTheory
