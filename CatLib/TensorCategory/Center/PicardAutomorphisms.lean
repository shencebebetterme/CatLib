/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:27:12 +08:00
-/
module

public import CatLib.TensorCategory.Center.PicardGroupoid
public import CatLib.TensorCategory.Module.ActionConjugation
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses

/-! # Automorphisms of an invertible module

Module autoequivalences up to module natural isomorphism are precisely
the invertible objects of the dual category up to isomorphism. Negative
induction identifies their group with the invertible classes of the base.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory MonoidalOpposite DualModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
universe u v
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    [BraidedCategory C] {M : PicardModule k C}
local notation "D" => DualModuleCategory C M.carrier k

/-- The module autoequivalence, regarded as an object of the dual category. -/
def dualObject (T : ModuleEquivalence C M.carrier M.carrier) : D := by
  let : T.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.toModuleFunctor
  exact mop ⟨T.toModuleFunctor,ModuleFunctor.equiv_rightExactLinear k T⟩

/-- The class of a module autoequivalence in the dual category. -/
def dualClass (f : M ⟶ M) : Skeleton D :=
  Quotient.liftOn f (fun T => toSkeleton (dualObject T)) (by
    rintro S T ⟨i⟩
    exact toSkeleton_eq_toSkeleton_iff.mpr ⟨(ObjectProperty.isoMk _ i).mop⟩)

@[simp] theorem dualClass_ofEquivalence (T : ModuleEquivalence C M.carrier M.carrier) :
    dualClass (ofEquivalence T) = toSkeleton (dualObject T) := rfl

@[simp] theorem dualClass_id (M : PicardModule k C) : dualClass (𝟙 M) = 1 := rfl

/-- Tensor in the dual category takes the outer functor first. -/
theorem dualClass_comp (f g : M ⟶ M) :
    dualClass (f ≫ g) = dualClass g * dualClass f := by
  obtain ⟨S,rfl⟩ := ofEquivalence_surjective f
  obtain ⟨T,rfl⟩ := ofEquivalence_surjective g
  exact Skeleton.toSkeleton_tensorObj (dualObject T) (dualObject S)

theorem dualClass_injective : Function.Injective (dualClass (M := M)) := by
  intro f g e
  obtain ⟨S,rfl⟩ := ofEquivalence_surjective f
  obtain ⟨T,rfl⟩ := ofEquivalence_surjective g
  obtain ⟨i⟩ := toSkeleton_eq_toSkeleton_iff.mp
    (show toSkeleton (dualObject S) = toSkeleton (dualObject T) from e)
  exact (ofEquivalence_eq_iff S T).mpr
    ⟨(rightExactModuleFunctor C M.carrier M.carrier k).ι.mapIso i.unmop⟩

/-- A two-sided tensor inverse in the dual category is a quasi-inverse
to the underlying functor. -/
theorem isEquivalence_of_invertible (X : D) (h : IsTensorInvertible X) :
    X.unmop.obj.toFunctor.IsEquivalence := by
  obtain ⟨Y,⟨e⟩,⟨f⟩⟩ := h
  let F := (rightExactModuleFunctor C M.carrier M.carrier k).ι ⋙ ModuleFunctor.forget
  let E := CategoryTheory.Equivalence.mk X.unmop.obj.toFunctor Y.unmop.obj.toFunctor
    (F.mapIso f.unmop).symm (F.mapIso e.unmop)
  exact E.isEquivalence_functor

/-- Automorphisms in the Picard groupoid, as tensor units of the dual. -/
def autDual (M : PicardModule k C) :
    Aut M →* (Skeleton (DualModuleCategory C M.carrier k))ˣ where
  toFun f := {
    val := dualClass f.asIso.hom
    inv := dualClass f.asIso.inv
    val_inv := by rw [← dualClass_comp, f.asIso.inv_hom_id, dualClass_id]
    inv_val := by rw [← dualClass_comp, f.asIso.hom_inv_id, dualClass_id] }
  map_one' := Units.ext (dualClass_id M)
  map_mul' f g := Units.ext (dualClass_comp g.asIso.hom f.asIso.hom)

theorem autDual_bijective (M : PicardModule k C) : Function.Bijective (autDual M) := by
  constructor
  · exact fun f g e => Aut.ext (Iso.ext (dualClass_injective (congrArg Units.val e)))
  · intro u
    let X := (fromSkeleton (DualModuleCategory C M.carrier k)).obj u.val
    have h : IsTensorInvertible X := (isTensorInvertible_iff_isUnit X).mpr
      ⟨u,(toSkeleton_fromSkeleton_obj u.val).symm⟩
    let T : ModuleEquivalence C M.carrier M.carrier :=
      { toModuleFunctor := X.unmop.obj, isEquivalence := isEquivalence_of_invertible X h }
    exact ⟨Aut.of (asIso (ofEquivalence T)), Units.ext (toSkeleton_fromSkeleton_obj u.val)⟩

/-- Negative induction, taking the unreversed source category by using
the central lift for the inverse braiding. -/
def negativeClasses (M : PicardModule k C) :
    Skeleton C ≃* Skeleton (DualModuleCategory C M.carrier k) := by
  let F := FusionCenter.reverseBraided (A := C) ⋙ centerAction C M.carrier k ⋙
    Center.forget (DualModuleCategory C M.carrier k)
  let : F.IsEquivalence := M.invertible
  let : F.Monoidal := by unfold F; infer_instance
  let : F.asEquivalence.functor.Monoidal := show F.Monoidal from inferInstance
  exact Skeleton.mulEquiv F.asEquivalence

/-- Negative induction identifies automorphisms at every Picard module
with the group of tensor-invertible classes of the base category. -/
def autEquiv (M : PicardModule k C) : Aut M ≃* (Skeleton C)ˣ :=
  (MulEquiv.ofBijective (autDual M) M.autDual_bijective).trans
    (Units.mapEquiv M.negativeClasses).symm

/-- Recognition on actual representatives of an invertible class. -/
theorem negative_aut (M : PicardModule k C) (f : Aut M) (X : C) :
    (M.autEquiv f).val = toSkeleton X ↔ dualClass f.asIso.hom =
      toSkeleton ((negativeInduction k C M.carrier).obj (mop X)) := by
  change M.negativeClasses.symm (dualClass f.asIso.hom) = toSkeleton X ↔ _
  rw [MulEquiv.symm_apply_eq]
  suffices M.negativeClasses (toSkeleton X) =
      toSkeleton ((negativeInduction k C M.carrier).obj (mop X)) by rw [this]
  exact toSkeleton_eq_toSkeleton_iff.mpr
    ⟨(negativeInduction k C M.carrier).mapIso (fromSkeletonToSkeletonIso X).mop⟩

/-- A central translation conjugates to the translation by the same
central object on the new module. -/
theorem dualClass_conjugate {N : PicardModule k C} (i : M ≅ N) (f : M ⟶ M)
    (Z : Center C) (h : dualClass f =
      toSkeleton ((centerAction C M.carrier k).obj Z).1) :
    dualClass (i.inv ≫ f ≫ i.hom) = toSkeleton ((centerAction C N.carrier k).obj Z).1 := by
  obtain ⟨T,t⟩ := ofEquivalence_surjective i.hom
  obtain ⟨S,rfl⟩ := ofEquivalence_surjective f
  have t' : ofEquivalence T.inverse = i.inv := by
    simp [t]
  rw [← t',← t, ← Category.assoc, ← ofEquivalence_trans, ← ofEquivalence_trans,
    dualClass_ofEquivalence]
  rw [dualClass_ofEquivalence] at h
  obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp h
  let a : S.toModuleFunctor ≅ ModuleFunctor.centralTranslation (M := M.carrier) Z :=
    (rightExactModuleFunctor C M.carrier M.carrier k).ι.mapIso e.unmop
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨(ObjectProperty.isoMk _
    ((ModuleFunctor.congr T T).functor.mapIso a ≪≫
      (ModuleFunctor.conjugateTranslation T Z).symm)).mop⟩

/-- The identification with invertible objects is independent of the
module presentation and of the chosen equivalence between presentations. -/
theorem autEquiv_conj {N : PicardModule k C} (i : M ≅ N) (f : Aut M) :
    N.autEquiv (Aut.autMulEquivOfIso i f) = M.autEquiv f := by
  apply Units.ext
  let X := (fromSkeleton C).obj (M.autEquiv f).val
  have e : (M.autEquiv f).val = toSkeleton X := (toSkeleton_fromSkeleton_obj _).symm
  rw [e, negative_aut]
  exact dualClass_conjugate i f.asIso.hom ((FusionCenter.reverseBraided (A := C)).obj X)
    ((M.negative_aut f X).mp e)

end CatLib.PicardModule
