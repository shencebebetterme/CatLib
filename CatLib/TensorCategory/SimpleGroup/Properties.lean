/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.SimpleGroup.
-/
module
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.TensorCategory.SimpleClass.Properties
public import CatLib.TensorCategory.SimpleGroup.Laws

@[expose] public section
/-! # Groups of simple objects: first properties -/

universe w w' v u u₁ v₁

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- In a pointed category, the units of the skeleton label all simples. -/
theorem _root_.CatLib.IsPointedTensorCategory.isGroupOfSimples {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [HasZeroMorphisms C] [Simple (𝟙_ C)] [Finite (SimpleClass C)]
    (h : IsPointedTensorCategory (C := C)) :
    IsGroupOfSimples (fun a => ((simpleClassEquivTensorUnits h).symm a).rep) := by
  let e := simpleClassEquivTensorUnits h
  have he (a : (Skeleton C)ˣ) : toSkeleton (e.symm a).rep = a :=
    congrArg Units.val (e.apply_symm_apply a)
  refine ⟨fun a => SimpleClass.simple_rep _, fun X hX => ?_, fun a b => ?_, h,
    Finite.of_equiv _ e⟩
  · refine ⟨e (.of X), ?_, fun b hb => ?_⟩
    · change Nonempty (X ≅ (e.symm (e (.of X))).rep)
      rw [e.symm_apply_apply]
      exact ⟨(SimpleClass.repOfIso X).symm⟩
    · apply e.symm.injective
      rw [e.symm_apply_apply]
      exact (show e.symm b = .of X by simpa using (SimpleClass.of_eq_iff.mpr hb).symm)
  · apply toSkeleton_eq_toSkeleton_iff.mp
    rw [Skeleton.toSkeleton_tensorObj, he, he, he, Units.val_mul]

namespace IsGroupOfSimples

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
  {G : Type w} [Group G] {x : G → C}

/-- A group of simple objects is finite. -/
theorem finite (hx : IsGroupOfSimples x) : Finite G :=
  hx.2.2.2.2

/-- In a category with a group of simple objects the tensor product of two simple objects is
simple. -/
theorem simple_tensor (hx : IsGroupOfSimples x) {X Y : C} (hX : Simple X) (hY : Simple Y) :
    Simple (X ⊗ Y) := by
  obtain ⟨g, ⟨i⟩⟩ := hx.exists_iso X hX
  obtain ⟨h, ⟨j⟩⟩ := hx.exists_iso Y hY
  obtain ⟨m⟩ := hx.tensor_iso g h
  have := hx.simple (g * h)
  exact Simple.of_iso (tensorIso i j ≪≫ m)

/-- The group of simple objects is determined by the category: two families of objects of
the same category, indexed by groups `G` and `H`, are related by an isomorphism of groups. -/
theorem exists_mulEquiv (hx : IsGroupOfSimples x) {H : Type w'} [Group H] {y : H → C}
    (hy : IsGroupOfSimples y) : ∃ e : G ≃* H, ∀ g : G, Nonempty (x g ≅ y (e g)) := by
  choose f hf using fun g => hy.exists_iso (x g) (hx.simple g)
  choose f' hf' using fun h => hx.exists_iso (y h) (hy.simple h)
  have hl : ∀ g, f' (f g) = g := fun g =>
    (hx.eq_of_iso ((hf g).some ≪≫ (hf' (f g)).some)).symm
  have hr : ∀ h, f (f' h) = h := fun h =>
    (hy.eq_of_iso ((hf' h).some ≪≫ (hf (f' h)).some)).symm
  refine ⟨{ toFun := f, invFun := f', left_inv := hl, right_inv := hr, map_mul' := ?_ }, hf⟩
  intro g g'
  obtain ⟨m⟩ := hx.tensor_iso g g'
  obtain ⟨n⟩ := hy.tensor_iso (f g) (f g')
  exact hy.eq_of_iso ((hf (g * g')).some.symm ≪≫ m.symm ≪≫
    tensorIso (hf g).some (hf g').some ≪≫ n)

/-- In a braided category a group of simple objects is commutative. -/
theorem mul_comm [BraidedCategory C] (hx : IsGroupOfSimples x) (g h : G) : g * h = h * g := by
  obtain ⟨i⟩ := hx.tensor_iso g h
  obtain ⟨j⟩ := hx.tensor_iso h g
  exact hx.eq_of_iso (i.symm ≪≫ β_ (x g) (x h) ≪≫ j)

/-- A group of simple objects may be reindexed along an isomorphism of groups. -/
theorem comp_mulEquiv (hx : IsGroupOfSimples x) {H : Type w'} [Group H] (e : H ≃* G) :
    IsGroupOfSimples (fun h => x (e h)) := by
  refine ⟨fun h => hx.1 (e h), fun X hX => ?_, fun h h' => ?_, hx.isPointed,
    @Finite.of_equiv H G hx.finite e.toEquiv.symm⟩
  · obtain ⟨g, hg, huniq⟩ := hx.2.1 X hX
    refine ⟨e.symm g, by simpa using hg, fun h hh => ?_⟩
    rw [← huniq (e h) hh, MulEquiv.symm_apply_apply]
  · simpa using hx.2.2.1 (e h) (e h')

/-- A monoidal equivalence carries a group of simple objects to a group of simple objects. -/
theorem map_of_isEquivalence {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    [HasZeroMorphisms D] (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] (hx : IsGroupOfSimples x) :
    IsGroupOfSimples (fun g => F.obj (x g)) := by
  have : Finite G := hx.finite
  have hx1 := hx.simple_unit
  have hFunit : Simple (F.obj (𝟙_ C)) := simple_obj F (𝟙_ C)
  refine IsGroupOfSimples.of_simple_unit
    (Simple.of_iso (Functor.Monoidal.εIso F)) (fun g => ?_) (fun Y hY => ?_) (fun g h => ?_)
  · have := hx.1 g
    exact simple_obj F _
  · have hs : Simple (F.inv.obj Y) := simple_obj F.inv Y
    obtain ⟨g, ⟨i⟩, huniq⟩ := hx.2.1 (F.inv.obj Y) hs
    refine ⟨g, ⟨(F.asEquivalence.counitIso.app Y).symm ≪≫ F.mapIso i⟩, fun g' ⟨i'⟩ => ?_⟩
    exact huniq g' ⟨i ≪≫ F.preimageIso (F.mapIso i.symm ≪≫
      F.asEquivalence.counitIso.app Y ≪≫ i')⟩
  · obtain ⟨i⟩ := hx.2.2.1 g h
    exact ⟨Functor.Monoidal.μIso F (x g) (x h) ≪≫ F.mapIso i⟩

end IsGroupOfSimples

namespace VecG

open groupCohomology

section Single

variable (k : Type u₁) [Field k] {G : Type v₁} [Group G] (ω : associatorCocycles G kˣ)

/-- The one-dimensional objects `δ_g` of the category of `G`-graded vector spaces over a
field, `G` finite, identify `G` with the group of isomorphism classes of simple objects. -/
theorem isGroupOfSimples_single [Finite G] :
    IsGroupOfSimples (fun g : G => single k ω g) := by
  refine IsGroupOfSimples.of_simple_unit (single_simple 1) (fun g => single_simple g)
    (fun X hX => ?_) (fun g h => nonempty_single_tensor_single_iso g h)
  obtain ⟨i, hi⟩ := exists_iso_single_of_simple X
  exact ⟨X.deg i, ⟨(asIso (incl X i)).symm⟩,
    fun g ⟨e⟩ => (single_iso_iff.1 ⟨asIso (incl X i) ≪≫ e⟩).symm⟩

end Single

end VecG

end CatLib.TensorCategory
