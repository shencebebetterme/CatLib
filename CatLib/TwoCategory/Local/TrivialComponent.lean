/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:23:47 +08:00
-/
module

public import CatLib.TwoCategory.Components
public import CatLib.TwoCategory.Condensation.Splitting
public import CatLib.TwoCategory.Rewriting
public import CatLib.TwoCategory.TwoVect.Sums
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # The component of a simple object with rank-one loops

If the identity is the only simple loop at a simple object, a simple
arrow out of it has invertible adjunction unit by Schur's lemma and the
mate correspondence. For simple target the counit splits, so left
whiskering with the arrow is faithful and reflects its invertibility.
Thus every linked simple object is equivalent to the original one.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits

variable {B : Type*} [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]
  {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X}

/-- Linear form of the adjunction correspondence sending the identity to
the unit. This version allows a non-strict bicategory. -/
def unitMate (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyLinear k B]
    (a : Bicategory.Adjunction f g) : (f ⟶ f) ≃ₗ[k] (𝟙 X ⟶ f ≫ g) where
  toEquiv := (Iso.homCongr (λ_ f).symm (Iso.refl f)).trans a.homEquiv₂
  map_add' u v := by
    change a.homEquiv₂ ((λ_ f).hom ≫ (u + v) ≫ 𝟙 f) =
      a.homEquiv₂ ((λ_ f).hom ≫ u ≫ 𝟙 f) + a.homEquiv₂ ((λ_ f).hom ≫ v ≫ 𝟙 f)
    simp only [Bicategory.Adjunction.homEquiv₂_apply, LocallyAdditive.add_whiskerRight,
      Preadditive.comp_add, Preadditive.add_comp]
  map_smul' r u := by
    change a.homEquiv₂ ((λ_ f).hom ≫ (r • u) ≫ 𝟙 f) =
      r • a.homEquiv₂ ((λ_ f).hom ≫ u ≫ 𝟙 f)
    simp only [Bicategory.Adjunction.homEquiv₂_apply, LocallyLinear.smul_whiskerRight,
      Linear.comp_smul, Linear.smul_comp]

variable (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]

@[simp] theorem unitMate_id [LocallyLinear k B] (a : Bicategory.Adjunction f g) :
    unitMate k a (𝟙 f) = a.unit := by
  change a.homEquiv₂ ((λ_ f).hom ≫ 𝟙 f ≫ 𝟙 f) = _
  rw [Bicategory.Adjunction.homEquiv₂_apply]
  bicategory

/-- If the endomorphisms of a simple arrow are scalar, so are the maps
from the identity to its composite with its adjoint. -/
theorem unit_spans [LocallyLinear k B] (a : Bicategory.Adjunction f g)
    [Simple f] (s : IsSplit k (X ⟶ Y)) (v : 𝟙 X ⟶ f ≫ g) :
    ∃ r : k, r • a.unit = v := by
  obtain ⟨r, hr⟩ := (s f).2 (End.of ((unitMate k a).symm v))
  have eq : r • 𝟙 f = (unitMate k a).symm v := by
    simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom hr
  exact ⟨r, by rw [← unitMate_id k a, ← map_smul, eq, LinearEquiv.apply_symm_apply]⟩

variable [LocallyFiniteSemisimple k B]

/-- The rank-one hypothesis makes the unit epic, since all simple
summands of its target are isomorphic to the identity. -/
theorem unit_isIso_of_rank_one [SimpleObject X] [Simple f]
    (a : Bicategory.Adjunction f g) (s : IsSplit k (X ⟶ Y))
    (hr : Subsingleton (SimpleClass (X ⟶ X))) : IsIso a.unit := by
  have nz : a.unit ≠ 0 := by
    rw [← unitMate_id k a]
    exact (map_ne_zero_iff _ (unitMate k a).injective).mpr (id_nonzero _)
  let := mono_of_nonzero_from_simple nz
  have : Epi a.unit := by
    constructor
    intro Z p q h
    apply Semisimple.map_ext_simple (𝟭 (X ⟶ X))
      (LocallyFiniteSemisimple.semisimple (k := k) (f ≫ g))
    intro i t
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp (hr.elim (SimpleClass.of (𝟙 X)) (SimpleClass.of i.rep))
    apply (cancel_epi e.hom).mp
    obtain ⟨r, he⟩ := unit_spans k a s (e.hom ≫ t)
    change e.hom ≫ t ≫ p = e.hom ≫ t ≫ q
    rw [← Category.assoc, ← Category.assoc, ← he, Linear.smul_comp, Linear.smul_comp, h]
  exact isIso_of_mono_of_epi a.unit

include k in
/-- The triangle implies that whiskering the counit gives an isomorphism.
The split counit makes this whiskering faithful. -/
theorem counit_isIso_of_unit_isIso [SimpleObject Y]
    (a : Bicategory.Adjunction f g) (hf : ¬ IsZero f) [IsIso a.unit] : IsIso a.counit := by
  let := counit_isSplitEpi k a hf
  let c : Condensation X Y := ⟨f,g,⟨section_ a.counit, a.counit, IsSplitEpi.id _⟩⟩
  have h : IsIso (leftZigzag a.unit a.counit) := by rw [a.left_triangle]; infer_instance
  have m : Mono (f ◁ a.counit) := by
    have t : IsIso (f ◁ a.counit) := by
      simpa only [leftZigzag, bicategoricalComp, isIso_comp_left_iff] using h
    infer_instance
  let : Mono a.counit := ⟨fun _ _ eq => c.whiskerLeft_injective
    ((cancel_mono (f ◁ a.counit)).mp (by rw [← whiskerLeft_comp, ← whiskerLeft_comp, eq]))⟩
  exact isIso_of_mono_of_epi _

/-- Every simple arrow out of a simple object with rank-one loops and
into another simple object is an equivalence. -/
def equivalenceOfSimple [IsAlgClosed k] [SimpleObject X] [SimpleObject Y] [Simple f]
    (a : Bicategory.Adjunction f g) (hr : Subsingleton (SimpleClass (X ⟶ X))) :
    Bicategory.Equivalence X Y := by
  let := LocallyFiniteSemisimple.finite (k := k) X Y
  let := unit_isIso_of_rank_one k a (split_of_isAlgClosed _ k) hr
  let := counit_isIso_of_unit_isIso k a (Simple.not_isZero f)
  exact Bicategory.Equivalence.mkOfAdjointifyCounit (asIso a.unit) (asIso a.counit)

include k in
/-- All simple objects linked to a simple object with rank-one loops
are equivalent to that object. -/
theorem Linked.equivalent_of_rank_one [IsAlgClosed k] [HasAdjoints B]
    [SimpleObject X] [SimpleObject Y] (h : Linked X Y)
    (hr : Subsingleton (SimpleClass (X ⟶ X))) :
    Nonempty (Bicategory.Equivalence X Y) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨i⟩ := (LocallyFiniteSemisimple.semisimple (k := k) p).nonempty_simpleClass hp
  let := HasAdjoints.isLeftAdjoint i.rep
  exact ⟨equivalenceOfSimple k (Bicategory.Adjunction.ofIsLeftAdjoint i.rep) hr⟩

include k in
/-- In the rank-one component, linking and object equivalence agree. -/
theorem Linked.iff_equivalent_of_rank_one [IsAlgClosed k] [HasAdjoints B]
    [SimpleObject X] [SimpleObject Y] (hr : Subsingleton (SimpleClass (X ⟶ X))) :
    Linked X Y ↔ Nonempty (Bicategory.Equivalence X Y) := by
  refine ⟨fun h => h.equivalent_of_rank_one k hr, ?_⟩
  rintro ⟨e⟩
  exact ⟨e.hom, fun z => Simple.not_isZero (𝟙 X)
    (((postcomp X e.inv).map_isZero z).of_iso e.unit)⟩

include k in
/-- Connectedness with one rank-one simple object gives a singleton
family of representatives of all the simple objects. -/
theorem Connected.finiteSimpleObjects_of_rank_one [IsAlgClosed k] [HasAdjoints B]
    (h : Connected B) (X : B) [s : SimpleObject X]
    (hr : Subsingleton (SimpleClass (X ⟶ X))) : FiniteSimpleObjects B :=
  ⟨1, fun _ => X, fun _ => s, fun Y t =>
    ⟨0, (h X Y s t).equivalent_of_rank_one k hr⟩⟩

section Comparison
variable {D : Type*} [Bicategory D] [∀ X Y : D, Abelian (X ⟶ Y)]
  (e : Biequivalence B D)

omit [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : D, Abelian (X ⟶ Y)] in
/-- Equivalences of hom categories preserve and reflect nonzero 1-cells. -/
theorem Biequivalence.linked_iff (X Y : B) :
    Linked X Y ↔ Linked (e.functor.obj X) (e.functor.obj Y) := by
  let := e.isBiequivalence.onHom X Y
  let A := (e.functor.mapFunctor X Y).asEquivalence
  exact ⟨fun ⟨f,hf⟩ => ⟨A.functor.obj f,
    fun z => hf (IsZero.of_full_of_faithful_of_isZero A.functor f z)⟩,
    fun ⟨g,hg⟩ => ⟨A.inverse.obj g,
    fun z => hg (IsZero.of_full_of_faithful_of_isZero A.inverse g z)⟩⟩

/-- Simplicity of the identity 1-cell is invariant under a biequivalence. -/
theorem Biequivalence.simpleObject_iff (X : B) :
    SimpleObject X ↔ SimpleObject (e.functor.obj X) := by
  let := e.isBiequivalence.onHom X X
  exact (simple_obj_iff (e.functor.mapFunctor X X) (𝟙 X)).symm.trans
    (Simple.iff_of_iso (e.functor.mapId X))

include e in
/-- A biequivalence reflects connectedness, without a linearity assumption. -/
theorem Biequivalence.connected_of_target (h : Connected D) : Connected B :=
  fun X Y s t => (e.linked_iff X Y).mpr (h _ _
    ((e.simpleObject_iff X).mp s) ((e.simpleObject_iff Y).mp t))

end Comparison

universe u
/-- In particular a bicategory biequivalent to 2Vect is connected. -/
theorem connected_of_biequivalence_twoVect {K : Type u} [Field K] [IsAlgClosed K]
    (e : Biequivalence B (TwoVect.{u,u+1} K)) : Connected B :=
  e.connected_of_target TwoVect.connected

end CatLib.TwoCategory
