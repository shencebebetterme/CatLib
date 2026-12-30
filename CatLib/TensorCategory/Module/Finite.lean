/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Linear.Exact
public import CatLib.CategoryTheory.Abelian.Finite
public import CatLib.CategoryTheory.Monoidal.Action.Linear
public import CatLib.TensorCategory.Module.FunctorTranslations
public import CatLib.TensorCategory.Module.DoubleReversal

@[expose] public section
/-!
# Finite module categories

Left and right module categories over a linear monoidal category whose underlying category is
finite, together with the functors and transformations between them.
Both functor duals are full subcategories of module functors. Their
actions come from the same translation construction.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅

namespace CategoryTheory

open Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction Functor.LaxLeftLinear
  Functor.LaxRightLinear

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]

section Finite

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (M : Type u₂) [Category.{v₂} M] [Abelian M] [Linear k M]

/-- A *finite left `C`-module category*: a left `C`-module category (`IsLinearLeftAction`: the
action is `k`-bilinear) whose underlying `k`-linear category is finite (`CatLib.FiniteAbelianCategory`), with the
action right exact in each variable (DSPS's convention that linear functors are right exact).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
class IsFiniteLeftModuleCategory [MonoidalLeftAction C M] : Prop
    extends CatLib.FiniteAbelianCategory k M, IsLinearLeftAction k C M where
  preservesFiniteColimits_actionLeft (c : C) :
    PreservesFiniteColimits (MonoidalLeftAction.actionLeft M c)
  preservesFiniteColimits_actionRight (m : M) :
    PreservesFiniteColimits (MonoidalLeftAction.actionRight C m)

/-- A *finite right `C`-module category*: `k`-bilinear right action (`IsLinearRightAction`) on a
finite `k`-linear category, right exact in each variable.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
class IsFiniteRightModuleCategory [MonoidalRightAction C M] : Prop
    extends CatLib.FiniteAbelianCategory k M, IsLinearRightAction k C M where
  preservesFiniteColimits_actionRight (c : C) :
    PreservesFiniteColimits (MonoidalRightAction.actionRight M c)
  preservesFiniteColimits_actionLeft (m : M) :
    PreservesFiniteColimits (MonoidalRightAction.actionLeft C m)

end Finite

variable (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N]

/-- Restrict module functors to the right exact linear ones, allowing
preadditive source and target categories. -/
def LeftModuleFunctor.objects [MonoidalLeftAction C M] [MonoidalLeftAction C N] :
    ObjectProperty (CatLib.ModuleFunctor C M N) :=
  ObjectProperty.inverseImage (CatLib.IsRightExactLinear k) CatLib.ModuleFunctor.forget

/-- A *left `C`-module functor* `M → N`: a right exact `k`-linear functor `F` with a natural
isomorphism `μₗ : c ⊙ₗ F m ≅ F (c ⊙ₗ m)` satisfying the pentagon and triangle relations (Mathlib's
`Functor.LeftLinear`; DSPS's `f_{c,m}` is `δₗ = μₗ⁻¹`).
Width: `M`, `N` are only preadditive and `k`-linear; the actions are unrestricted.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.7.
Catalogue: qt-def-module-functor-2. -/
abbrev LeftModuleFunctor [MonoidalLeftAction C M] [MonoidalLeftAction C N] :=
  (LeftModuleFunctor.objects k C M N).FullSubcategory

/-- For abelian modules this is precisely the object property used in the dual category. -/
theorem LeftModuleFunctor.objects_eq_rightExactModuleFunctor
    (A B : Type*) [Category* A] [Category* B] [Abelian A] [Abelian B]
    [Linear k A] [Linear k B] [MonoidalLeftAction C A] [MonoidalLeftAction C B] :
    objects k C A B = CatLib.rightExactModuleFunctor C A B k := by
  funext F
  exact propext (CatLib.rightExactLinear_iff k (F := F.toFunctor)).symm

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
open MonoidalOpposite

/-- A *right `C`-module functor* `M → N`: a right exact `k`-linear functor with a coherent natural
isomorphism `μᵣ : F m ⊙ᵣ c ≅ F (m ⊙ᵣ c)` (Mathlib's `Functor.RightLinear`). These are the left
module functors over the monoidal category with the reversed tensor product
(`CatLib.ModuleFunctor.ofRightLinear`). Dictionary: `f = δᵣ = μᵣ⁻¹` (the
right-handed mirror of DSPS's `f`). Width: `M`, `N` are only preadditive and `k`-linear; the actions
are unrestricted.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.7.
Catalogue: qt-def-module-functor-2. -/
abbrev RightModuleFunctor [MonoidalRightAction C M] [MonoidalRightAction C N] :=
  LeftModuleFunctor k Cᴹᵒᵖ M N

namespace RightModuleFunctor

variable {k C M N} [MonoidalRightAction C M] [MonoidalRightAction C N]

/-- The underlying functor of a module functor in the right-handed convention. -/
abbrev functor (F : RightModuleFunctor k C M N) : M ⥤ N := F.obj.toFunctor

instance rightLinear (F : RightModuleFunctor k C M N) : F.functor.RightLinear C :=
  F.obj.toRightLinear

theorem isRightExactLinear (F : RightModuleFunctor k C M N) :
    CatLib.IsRightExactLinear k F.functor := F.property

/-- Bundle the action constraints in right-handed order. -/
abbrev ofFunctor (F : M ⥤ N) [F.RightLinear C] (h : CatLib.IsRightExactLinear k F) :
    RightModuleFunctor k C M N :=
  ⟨CatLib.ModuleFunctor.ofRightLinear C F, h⟩

end RightModuleFunctor

variable {k M N}

/-- A *left `C`-module transformation* `η : F ⟶ G` of left `C`-module functors: a natural
transformation with `(c ⊴ₗ η_m) ≫ μₗ^G_{c,m} = μₗ^F_{c,m} ≫ η_{c ⊙ₗ m}`, i.e. DSPS's
`(id_c ⊗ η_m) ∘ f_{c,m} = g_{c,m} ∘ η_{c⊗m}` with `f = (μₗ^F)⁻¹`, `g = (μₗ^G)⁻¹`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.8.
Catalogue: qt-def-module-natural-transformation. -/
def NatTrans.IsLeftLinear {F G : M ⥤ N} [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [F.LaxLeftLinear C] [G.LaxLeftLinear C] (η : F ⟶ G) : Prop :=
  ∀ (c : C) (m : M), c ⊴ₗ η.app m ≫ μₗ G c m = μₗ F c m ≫ η.app (c ⊙ₗ m)

/-- A *right `C`-module transformation* `η : F ⟶ G`:
`(η_m ⊵ᵣ c) ≫ μᵣ^G_{m,c} = μᵣ^F_{m,c} ≫ η_{m ⊙ᵣ c}`. A bimodule transformation is both. With the
inverse structure maps this is the condition as printed in the source
(`CategoryTheory.NatTrans.isRightLinear_iff_comp_eq`). Between the functors `N ⊗ -` and `N' ⊗ -` of
two bimodules these are the maps from `N` to `N'`
(`Bimod.TensorFunctorData.isRightLinear_iff_existsUnique`).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.8.
Catalogue: qt-def-module-natural-transformation. -/
def NatTrans.IsRightLinear {F G : M ⥤ N} [MonoidalRightAction C M] [MonoidalRightAction C N]
    [F.LaxRightLinear C] [G.LaxRightLinear C] (η : F ⟶ G) : Prop :=
  ∀ (m : M) (c : C), η.app m ⊵ᵣ c ≫ μᵣ G m c = μᵣ F m c ≫ η.app (m ⊙ᵣ c)

namespace RightModuleFunctor

variable {C} [MonoidalRightAction C M] [MonoidalRightAction C N]
    {F G : RightModuleFunctor k C M N}

/-- Forget the right lineator on a module transformation. -/
abbrev natTrans (η : F ⟶ G) : F.functor ⟶ G.functor := η.hom.hom

theorem hom_ext {η θ : F ⟶ G} (h : natTrans η = natTrans θ) : η = θ :=
  ObjectProperty.hom_ext _ (CatLib.ModuleFunctor.Hom.ext h)

/-- A right module transformation in the original order of the actions. -/
def homMk (η : F.functor ⟶ G.functor) (h : NatTrans.IsRightLinear C η) : F ⟶ G :=
  ObjectProperty.homMk ⟨η, fun X m => (h m X.unmop).symm⟩

theorem isRightLinear (η : F ⟶ G) : NatTrans.IsRightLinear C
    (natTrans η) :=
  fun m X => (η.hom.comm (mop X) m).symm

end RightModuleFunctor

variable (k M N)

/-- The left exact linear module functors form a full subcategory. -/
def LeftExactModuleFunctor.objects (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C N] [MonoidalLeftAction C M] :
    ObjectProperty (CatLib.ModuleFunctor C N M) :=
  fun F => F.toFunctor.Additive ∧ F.toFunctor.Linear k ∧ PreservesFiniteLimits F.toFunctor

/-- An object of `Fun^L_C(N, M)`: a left exact (not necessarily right exact) `k`-linear left
`C`-module functor `N → M`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
abbrev LeftExactModuleFunctor (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C N]
    [MonoidalLeftAction C M] :=
  (LeftExactModuleFunctor.objects k C N M).FullSubcategory

namespace LeftExactModuleFunctor

variable {k C M N} [MonoidalLeftAction C N] [MonoidalLeftAction C M]

/-- Morphisms of `Fun^L_C(N, M)` are determined by their underlying natural transformations.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
@[ext]
theorem hom_ext {F G : LeftExactModuleFunctor k C N M} {α β : F ⟶ G}
    (h : α.hom.hom = β.hom.hom) : α = β :=
  ObjectProperty.hom_ext _ (CatLib.ModuleFunctor.Hom.ext h)

/-- The underlying transformation of an identity morphism of `Fun^L_C(N, M)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
@[simp]
theorem id_natTrans (F : LeftExactModuleFunctor k C N M) : (𝟙 F : F ⟶ F).hom.hom = 𝟙 F.obj.toFunctor :=
  rfl

/-- The underlying transformation of a composite in `Fun^L_C(N, M)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
@[simp]
theorem comp_natTrans {F G H : LeftExactModuleFunctor k C N M} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).hom.hom = α.hom.hom ≫ β.hom.hom :=
  rfl

/-- An isomorphism of `Fun^L_C(N, M)` from a left `C`-module natural isomorphism of the
underlying functors (the inverse is then a left `C`-module transformation).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
def isoMk {F G : LeftExactModuleFunctor k C N M} (e : F.obj.toFunctor ≅ G.obj.toFunctor)
    (he : NatTrans.IsLeftLinear C e.hom) : F ≅ G :=
  CatLib.ModuleFunctor.subcategoryIso e (fun c n => (he c n).symm)

end LeftExactModuleFunctor

section Actions

variable {k C M N}

variable (D : Type u₄) [Category.{v₄} D] [MonoidalCategory D]

namespace LeftExactModuleFunctor

section RightAction

variable [MonoidalLeftAction C M] [MonoidalRightAction D M] [t : CatLib.BimoduleCategory C D M]
  [MonoidalLeftAction C N]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Additive]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Linear k]
  [∀ d : D, PreservesFiniteLimits (MonoidalRightAction.actionRight M d)]

/-- The object `F ⊙ᵣ d = F ⋙ (− ⊙ᵣ d)` of `Fun^L_C(N, M)`, for `M` a `C`-`D`-bimodule category on
which `− ⊙ᵣ d` is additive, `k`-linear and left exact; its lineator is built from the middle
associator of `M`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
theorem post_stable (F : LeftExactModuleFunctor k C N M) (d : D) :
    objects k C N M (F.obj.comp (t.rightTranslations.obj d)) := by
  obtain ⟨ha, hl, hp⟩ := F.property
  let H := F.obj.toFunctor ⋙ MonoidalRightAction.actionRight M d
  exact ⟨inferInstanceAs H.Additive, inferInstanceAs (H.Linear k),
    inferInstanceAs (PreservesFiniteLimits H)⟩

/-- The right `D`-action on `Fun^L_C(N, M)` by post-composition, `F ⊙ᵣ d = F ⋙ (− ⊙ᵣ d)`, for a
`C`-`D`-bimodule category `M`. It is defined under the explicit hypotheses that each `− ⊙ᵣ d` on
`M` is additive, `k`-linear and preserves finite limits (DSPS Corollary 2.2.14 gives exactness for
finite bimodule categories over finite tensor categories). Post-composition makes `D` act on the
right; DSPS call the result a `D`–`E`-bimodule, with `D` written on the left.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
noncomputable instance rightAction : MonoidalRightAction D (LeftExactModuleFunctor k C N M) :=
  CatLib.ModuleFunctor.postAction (objects k C N M) (D := D) (post_stable D)

end RightAction

section LeftAction

variable (E : Type u₅) [Category.{v₅} E] [MonoidalCategory E]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] [MonoidalRightAction E N]
  [s : CatLib.BimoduleCategory C E N]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Additive]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Linear k]
  [∀ e : E, PreservesFiniteLimits (MonoidalRightAction.actionRight N e)]

/-- The object `e ⊙ₗ F = (− ⊙ᵣ e) ⋙ F` of `Fun^L_C(N, M)`, for `N` a `C`-`E`-bimodule category on
which `− ⊙ᵣ e` is additive, `k`-linear and left exact; its lineator is built from the middle
associator of `N`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
theorem pre_stable (e : E) (F : LeftExactModuleFunctor k C N M) :
    objects k C N M ((s.rightTranslations.obj e).comp F.obj) := by
  obtain ⟨ha, hl, hp⟩ := F.property
  let H := MonoidalRightAction.actionRight N e ⋙ F.obj.toFunctor
  exact ⟨inferInstanceAs H.Additive, inferInstanceAs (H.Linear k),
    inferInstanceAs (PreservesFiniteLimits H)⟩

/-- The left `E`-action on `Fun^L_C(N, M)` by pre-composition, `e ⊙ₗ F = (− ⊙ᵣ e) ⋙ F`, for a
`C`-`E`-bimodule category `N`. It is defined under the explicit hypotheses that each `− ⊙ᵣ e` on
`N` is additive, `k`-linear and preserves finite limits (DSPS Corollary 2.2.14 gives exactness for
finite bimodule categories over finite tensor categories). Pre-composition makes `E` act on the
left; DSPS call the result a `D`–`E`-bimodule, with `E` written on the right.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
noncomputable instance leftAction : MonoidalLeftAction E (LeftExactModuleFunctor k C N M) :=
  CatLib.ModuleFunctor.preAction (objects k C N M) (E := E) (pre_stable E)

end LeftAction

section Bimodule

variable (E : Type u₅) [Category.{v₅} E] [MonoidalCategory E]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [t : CatLib.BimoduleCategory C D M]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Additive]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Linear k]
  [∀ d : D, PreservesFiniteLimits (MonoidalRightAction.actionRight M d)]
  [MonoidalLeftAction C N] [MonoidalRightAction E N] [s : CatLib.BimoduleCategory C E N]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Additive]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Linear k]
  [∀ e : E, PreservesFiniteLimits (MonoidalRightAction.actionRight N e)]

/-- The bimodule structure of `Fun^L_C(N, M)`, for bimodule categories `_C M_D` and `_C N_E` on
which each `− ⊙ᵣ d` and `− ⊙ᵣ e` is additive, `k`-linear and left exact: the left `E`-action
`leftAction` and the right `D`-action `rightAction`, with middle associator the identity of the
common underlying functor `(e ⊙ₗ F) ⊙ᵣ d = (− ⊙ᵣ e) ⋙ F ⋙ (− ⊙ᵣ d) = e ⊙ₗ (F ⊙ᵣ d)`. DSPS write
`_D Fun^L_C(N, M)_E`, with `D` on the left and `E` on the right.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, before Lemma 2.4.8.
Catalogue: qt-not-bimodule-category-of-left-exact-module-functors. -/
noncomputable instance bimoduleAction : CatLib.BimoduleCategory E D (LeftExactModuleFunctor k C N M) :=
  CatLib.ModuleFunctor.prePostAction (objects k C N M) (D := D) (E := E)
    (pre_stable E) (post_stable D)

end Bimodule

end LeftExactModuleFunctor

end Actions

/-- A `C`-`D`-bimodule category `M` (`CatLib.BimoduleCategory C D M`: a left `C`-action and a right
`D`-action with a middle associator `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)`) is *exact* if it is exact
as a left `C ⊠ Dᵐᵖ`-module. In DSPS's regime, the base field perfect (so that `C ⊠ Dᵐᵖ` is a finite
tensor category, DSPS p. 34), `C` and `D` finite tensor categories and `M` a finite bimodule
category, the objects `P ⊠ Q` with `P`, `Q` projective form a jointly generating family of
projectives of `C ⊠ Dᵐᵖ`, and by DSPS Lemma 2.3.6 exactness is expressed by the following projectivity test.
`(P ⊙ₗ m) ⊙ᵣ Q` is projective for all projective `P`, `Q` and all `m`. The predicate
itself uses the two actions and makes sense without finiteness assumptions.
The comparison with the Deligne product criterion is due to DSPS.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.3.2.
Catalogue: qt-def-exact-bimodule-category. -/
def IsExactBimoduleCategory (D : Type u₄) [Category.{v₄} D] [MonoidalCategory D]
    (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [CatLib.BimoduleCategory C D M] : Prop :=
  ∀ (P : C) (Q : D) (m : M), Projective P → Projective Q → Projective ((P ⊙ₗ m) ⊙ᵣ Q)

end CategoryTheory
