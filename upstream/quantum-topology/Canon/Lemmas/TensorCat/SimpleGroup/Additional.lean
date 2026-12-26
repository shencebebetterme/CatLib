/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.SimpleGroup.
-/
module
public import Canon.Lemmas.CategoryTheory.TensorInverse.Additional
public import Canon.Lemmas.TensorCat.SimpleClass.Additional
public import Canon.Lemmas.TensorCat.SimpleGroup

@[expose] public section
/-! # Groups of simple objects: first properties -/

universe w w' v u u₁ v₁

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace IsGroupOfSimples

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
  {G : Type w} [Group G] {x : G → C}

/-- A group of simple objects is finite. -/
theorem finite (hx : IsGroupOfSimples x) : Finite G :=
  hx.2.2.2.2

/-- The member of index `g⁻¹` is a right inverse of the member of index `g` for the tensor
product, when the unit object is simple. -/
theorem tensor_inv_iso (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) (g : G) :
    Nonempty (x g ⊗ x g⁻¹ ≅ 𝟙_ C) := by
  obtain ⟨j⟩ := hx.tensor_iso g g⁻¹
  obtain ⟨i⟩ := hx.unit_iso h1
  exact ⟨j ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ i⟩

/-- The member of index `g⁻¹` is a left inverse of the member of index `g` for the tensor
product, when the unit object is simple. -/
theorem inv_tensor_iso (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) (g : G) :
    Nonempty (x g⁻¹ ⊗ x g ≅ 𝟙_ C) := by
  obtain ⟨j⟩ := hx.tensor_iso g⁻¹ g
  obtain ⟨i⟩ := hx.unit_iso h1
  exact ⟨j ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ i⟩

/-- In a category with a group of simple objects the tensor product of two simple objects is
simple. -/
theorem simple_tensor (hx : IsGroupOfSimples x) {X Y : C} (hX : Simple X) (hY : Simple Y) :
    Simple (X ⊗ Y) := by
  obtain ⟨g, ⟨i⟩⟩ := hx.exists_iso X hX
  obtain ⟨h, ⟨j⟩⟩ := hx.exists_iso Y hY
  obtain ⟨m⟩ := hx.tensor_iso g h
  have := hx.simple (g * h)
  exact Simple.of_iso (tensorIso i j ≪≫ m)

/-- The class in `O(C)` of the member of index `g`. -/
noncomputable def toSimpleClass (hx : IsGroupOfSimples x) (g : G) : SimpleClass C :=
  @SimpleClass.mk C _ _ (x g) (hx.simple g)

/-- A group of simple objects is in bijection with the isomorphism classes of simple
objects. -/
theorem toSimpleClass_bijective (hx : IsGroupOfSimples x) :
    Function.Bijective hx.toSimpleClass := by
  constructor
  · intro g h e
    have := hx.simple g
    have := hx.simple h
    exact hx.eq_of_iso ((SimpleClass.mk_eq_mk_iff (x g) (x h)).mp e).some
  · intro a
    obtain ⟨g, ⟨i⟩⟩ := hx.exists_iso a.out inferInstance
    refine ⟨g, ?_⟩
    have := hx.simple g
    rw [← SimpleClass.mk_out a]
    exact (SimpleClass.mk_eq_mk_iff (x g) a.out).mpr ⟨i.symm⟩

/-- The rank of a category with a group `G` of simple objects is the cardinality of `G`. -/
theorem rank_eq_card (hx : IsGroupOfSimples x) : rank C = Nat.card G :=
  (Nat.card_congr (Equiv.ofBijective _ hx.toSimpleClass_bijective)).symm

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

/-- The homomorphism from a group of simple objects to the group of units of the monoid
`Skeleton C` of isomorphism classes of objects, sending `g` to the class of `x g`. -/
noncomputable def toUnitsSkeleton (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) :
    G →* (Skeleton C)ˣ where
  toFun g :=
    { val := toSkeleton (x g)
      inv := toSkeleton (x g⁻¹)
      val_inv := by
        rw [← Skeleton.toSkeleton_tensorObj]
        exact Quotient.sound (hx.tensor_inv_iso h1 g)
      inv_val := by
        rw [← Skeleton.toSkeleton_tensorObj]
        exact Quotient.sound (hx.inv_tensor_iso h1 g) }
  map_one' := Units.ext (Quotient.sound (hx.unit_iso h1))
  map_mul' g h := Units.ext (by
    change toSkeleton (x (g * h)) = toSkeleton (x g) * toSkeleton (x h)
    rw [← Skeleton.toSkeleton_tensorObj]
    exact Quotient.sound ⟨(hx.tensor_iso g h).some.symm⟩)

/-- The class of `x g` is the value of the homomorphism to the units of `Skeleton C`. -/
theorem coe_toUnitsSkeleton (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) (g : G) :
    (hx.toUnitsSkeleton h1 g : Skeleton C) = toSkeleton (x g) :=
  rfl

/-- A group of simple objects of a category with simple unit object is isomorphic to the
group of units of the monoid of isomorphism classes of objects, that is, to the group of
isomorphism classes of invertible objects. -/
theorem toUnitsSkeleton_bijective (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) :
    Function.Bijective (hx.toUnitsSkeleton h1) := by
  constructor
  · intro g h e
    have e' : toSkeleton (x g) = toSkeleton (x h) := congrArg Units.val e
    exact hx.eq_of_iso (Quotient.exact e').some
  · intro u
    obtain ⟨X, hX⟩ := Quotient.exists_rep (u : Skeleton C)
    change toSkeleton X = (u : Skeleton C) at hX
    have hu : IsUnit (toSkeleton X) := by
      rw [hX]
      exact u.isUnit
    obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff X).1 hu
    have hs : Simple X := simple_of_tensorIso_unit e₁ e₂
    obtain ⟨g, ⟨i⟩⟩ := hx.exists_iso X hs
    refine ⟨g, Units.ext ?_⟩
    rw [coe_toUnitsSkeleton, ← hX]
    exact Quotient.sound ⟨i.symm⟩

/-- In a braided category a group of simple objects is commutative. -/
theorem mul_comm [BraidedCategory C] (hx : IsGroupOfSimples x) (g h : G) : g * h = h * g := by
  obtain ⟨i⟩ := hx.tensor_iso g h
  obtain ⟨j⟩ := hx.tensor_iso h g
  exact hx.eq_of_iso (i.symm ≪≫ β_ (x g) (x h) ≪≫ j)

/-- A pointed monoidal category with simple unit object and finitely many classes of simple
objects has a group of simple objects:
chosen representatives of the units of the monoid `Skeleton C` of isomorphism classes of
objects. -/
theorem _root_.TensorCat.IsPointed.exists_isGroupOfSimples (hC : IsPointed C)
    (h1 : Simple (𝟙_ C)) [Finite (SimpleClass C)] :
    ∃ x : (Skeleton C)ˣ → C, IsGroupOfSimples x := by
  have hsimple : ∀ a : (Skeleton C)ˣ, Simple ((fromSkeleton C).obj a.1) := fun a => by
    have hu : IsUnit (toSkeleton ((fromSkeleton C).obj a.1)) := by
      rw [toSkeleton_fromSkeleton_obj]
      exact a.isUnit
    obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff _).1 hu
    exact simple_of_tensorIso_unit e₁ e₂
  have hfin : Finite (Skeleton C)ˣ :=
    Finite.of_injective (fun a => @SimpleClass.mk C _ _ _ (hsimple a)) fun a b h => by
      obtain ⟨i⟩ := (@SimpleClass.mk_eq_mk_iff C _ _ _ _ (hsimple a) (hsimple b)).1 h
      have h' := congr_toSkeleton_of_iso i
      rw [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at h'
      exact Units.ext h'
  refine ⟨fun a => (fromSkeleton C).obj a.1, fun a => ?_, fun X hX => ?_, fun a b => ?_, hC,
    hfin⟩
  · have hu : IsUnit (toSkeleton ((fromSkeleton C).obj a.1)) := by
      rw [toSkeleton_fromSkeleton_obj]
      exact a.isUnit
    obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff _).1 hu
    exact simple_of_tensorIso_unit e₁ e₂
  · obtain ⟨Y, _, _, _⟩ := hC X hX
    have hu : IsUnit (toSkeleton X) :=
      (isUnit_toSkeleton_iff X).2 ⟨Y, ⟨(asIso (η_ X Y)).symm⟩, ⟨asIso (ε_ X Y)⟩⟩
    refine ⟨hu.unit, ⟨(fromSkeletonToSkeletonIso X).symm⟩, fun b ⟨i⟩ => Units.ext ?_⟩
    have h := congr_toSkeleton_of_iso i
    rw [toSkeleton_fromSkeleton_obj] at h
    rw [IsUnit.unit_spec, h]
  · exact toSkeleton_eq_iff.mp (by
      rw [Skeleton.toSkeleton_tensorObj]
      simp only [toSkeleton_fromSkeleton_obj, Units.val_mul])

/-- A group of simple objects may be reindexed along an isomorphism of groups. -/
theorem comp_mulEquiv (hx : IsGroupOfSimples x) {H : Type w'} [Group H] (e : H ≃* G) :
    IsGroupOfSimples (fun h => x (e h)) := by
  refine ⟨fun h => hx.1 (e h), fun X hX => ?_, fun h h' => ?_, hx.isPointed,
    @Finite.of_equiv H G hx.finite e.toEquiv.symm⟩
  · obtain ⟨g, hg, huniq⟩ := hx.2.1 X hX
    refine ⟨e.symm g, by simpa using hg, fun h hh => ?_⟩
    rw [← huniq (e h) hh, MulEquiv.symm_apply_apply]
  · simpa using hx.2.2.1 (e h) (e h')

/-- The member of index `g` of a group of simple objects is its own inverse for the tensor
product exactly when `g * g = 1`, when the unit object is simple. -/
theorem mul_self_eq_one_iff (hx : IsGroupOfSimples x) (h1 : Simple (𝟙_ C)) (g : G) :
    g * g = 1 ↔ Nonempty (x g ⊗ x g ≅ 𝟙_ C) := by
  obtain ⟨i⟩ := hx.tensor_iso g g
  obtain ⟨j⟩ := hx.unit_iso h1
  constructor
  · intro h
    exact ⟨i ≪≫ eqToIso (by rw [h]) ≪≫ j⟩
  · rintro ⟨e⟩
    exact hx.eq_of_iso (i.symm ≪≫ e ≪≫ j.symm)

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

variable (k : Type u₁) [Field k] {G : Type v₁} [Group G] (ω : mulCocycles₃ G kˣ)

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

end TensorCat
