/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:19:35 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.ReverseTensor
public import CatLib.TensorCategory.Condensation.LocalBraiding
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Changing the tensor convention on local modules

The left actions `ρ_N c_{A,N}` and `ρ_N c_{N,A}⁻¹` agree for local `N`. The two
relative tensor products therefore have canonically isomorphic quotients. The identity
on right modules reverses the local crossing when the input crossing is reversed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

section Coequalizer
variable {C : Type*} [Category* C] [HasCoequalizers C]

/-- Replacing the second arrow of a coequalizer by an equal arrow gives its canonical isomorphism. -/
def coequalizerCongrRight {X Y : C} (f : X ⟶ Y) {g g' : X ⟶ Y} (h : g = g') :
    coequalizer f g ≅ coequalizer f g' := eqToIso (congrArg (fun t => coequalizer f t) h)

theorem coequalizerCongrRight_π {X Y : C} (f : X ⟶ Y) {g g' : X ⟶ Y} (h : g = g') :
    coequalizer.π f g ≫ (coequalizerCongrRight f h).hom = coequalizer.π f g' := by
  cases h
  simp [coequalizerCongrRight]

end Coequalizer

namespace LocalModules
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] (A : C) [MonObj A]

/-- The same locality predicate may be tested with the reverse braiding. -/
theorem isLocal_reverse_iff (M : RightModules A) :
    (letI := reverseBraiding C; IsLocalModule A M) ↔ IsLocalModule A M :=
  (@isLocalModule_iff C _ _ (reverseBraiding C) A _ M).trans (eq_comm.trans (isLocalModule_iff M).symm)

/-- Local right modules formed using the reverse crossing on `C`. -/
abbrev Reverse := @LocalModules C _ _ (reverseBraiding C) A _

/-- Reversing the ambient crossing preserves the category of local modules on objects and arrows. -/
def reverseEquivalence : LocalModules A ≌ Reverse A where
  functor := (@IsLocalModule C _ _ (reverseBraiding C) A _).lift (IsLocalModule A).ι
    (fun M => (isLocal_reverse_iff A M.obj).mpr M.property)
  inverse := (IsLocalModule A).lift (@IsLocalModule C _ _ (reverseBraiding C) A _).ι
    (fun M => (isLocal_reverse_iff A M.obj).mp M.property)
  unitIso := Iso.refl _
  counitIso := Iso.refl _

variable [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

@[instance_reducible] def negativeLocalMonoidal : MonoidalCategory (Reverse A) := by
  let comm := RightModules.commutative_reverse A
  letI := reverseBraiding C
  letI := comm
  exact inferInstanceAs (MonoidalCategory (LocalModules A))

attribute [local instance] negativeLocalMonoidal
local instance (priority := 2000) : MonoidalCategoryStruct (Reverse A) :=
  (negativeLocalMonoidal A).toMonoidalCategoryStruct
local notation "F" => CategoryTheory.Equivalence.functor (reverseEquivalence A)
local notation "V" => @forget C _ _ (reverseBraiding C) A _

/-- The negative quotient map `q₋ : M ⊗ N → U(M ⊗₋ N)`. -/
abbrev negativeQuotient (M N : Reverse A) : M.obj.A ⊗ N.obj.A ⟶ (M ⊗ N).obj.A :=
  let comm := RightModules.commutative_reverse A
  letI := reverseBraiding C
  letI := comm
  RightModules.tensorQuotient M.obj N.obj

/-- On local modules `U(M ⊗₋ N) ≅ U(M ⊗₊ N)` since the two coequalizer pairs agree. -/
def changeTensorCarrier (M N : LocalModules A) :
    ((F).obj M ⊗ (F).obj N).obj.A ≅ (M ⊗ N).obj.A :=
  coequalizerCongrRight (M.obj.a ▷ N.obj.A) (congrArg
    (fun f : A ⊗ N.obj.A ⟶ N.obj.A => (α_ M.obj.A A N.obj.A).hom ≫ M.obj.A ◁ f)
    ((isLocalModule_iff N.obj).mp N.property).symm)

@[reassoc] theorem negativeQuotient_changeTensor (M N : LocalModules A) :
    negativeQuotient A ((F).obj M) ((F).obj N) ≫ (changeTensorCarrier A M N).hom =
      RightModules.tensorQuotient M.obj N.obj :=
  coequalizerCongrRight_π _ _

/-- The quotient comparison is right-linear and hence gives an isomorphism of local modules. -/
def changeTensorIso (M N : LocalModules A) : (F).obj M ⊗ (F).obj N ≅ (F).obj (M ⊗ N) := by
  apply ObjectProperty.isoMk
  refine Monad.Algebra.isoMk (changeTensorCarrier A M N) ?_
  let q := negativeQuotient A ((F).obj M) ((F).obj N)
  have epi : Epi (q ▷ A) := by
    let comm := RightModules.commutative_reverse A
    let := reverseBraiding C
    let := comm
    exact inferInstanceAs (Epi (RightModules.tensorQuotient M.obj N.obj ▷ A))
  apply (cancel_epi (q ▷ A)).mp
  have act := @RightModules.tensorQuotient_action C _ _ _ _ _ (reverseBraiding C) _ _ (RightModules.commutative_reverse A) M.obj N.obj
  have eq := negativeQuotient_changeTensor A M N
  change q ▷ A ≫ (changeTensorCarrier A M N).hom ▷ A ≫ (M.obj ⊗ N.obj).a =
    q ▷ A ≫ _ ≫ (changeTensorCarrier A M N).hom
  erw [← comp_whiskerRight_assoc, eq, RightModules.tensorQuotient_action, reassoc_of% act, eq]

local instance : (V).LaxMonoidal := by
  let comm := RightModules.commutative_reverse A
  letI := reverseBraiding C
  letI := comm
  exact inferInstanceAs (forget A).LaxMonoidal

theorem negativeForget_tensorator (M N : Reverse A) :
    μ (V) M N = negativeQuotient A M N := by
  let comm := RightModules.commutative_reverse A
  let := reverseBraiding C
  let := comm
  exact forget_tensorator A M N

local instance (M N : Reverse A) : Epi (μ (V) M N) := by
  rw [negativeForget_tensorator]
  let comm := RightModules.commutative_reverse A
  let := reverseBraiding C
  let := comm
  exact inferInstanceAs (Epi (RightModules.tensorQuotient M.obj N.obj))

local instance (M N T : Reverse A) : Epi (μ (V) M N ▷ (V).obj T) := by
  rw [negativeForget_tensorator]
  let comm := RightModules.commutative_reverse A
  let := reverseBraiding C
  let := comm
  exact inferInstanceAs (Epi (RightModules.tensorQuotient M.obj N.obj ▷ T.obj.A))

/-- The identity on local modules is strong monoidal with tensor comparison characterized
by `q₋ ≫ φ = q₊`. Both relative products have the same regular unit. -/
@[instance_reducible] def reverseEquivalenceMonoidal : (F).Monoidal := by
  letI : (F ⋙ V).LaxMonoidal := inferInstanceAs (forget A).LaxMonoidal
  let unit : 𝟙_ (Reverse A) ≅ (F).obj (𝟙_ (LocalModules A)) := Iso.refl _
  letI : (F).LaxMonoidal := by
    apply laxMonoidalOfComposite F V unit.hom (fun M N => (changeTensorIso A M N).hom)
    · change _ ≫ 𝟙 A = _
      rw [Category.comp_id]
      rfl
    · intro M N
      rw [negativeForget_tensorator]
      exact (negativeQuotient_changeTensor A M N).trans (forget_tensorator A M N).symm
  letI : IsIso (ε (F)) := unit.isIso_hom
  letI (M N : LocalModules A) : IsIso (μ (F) M N) := (changeTensorIso A M N).isIso_hom
  exact Functor.Monoidal.ofLaxMonoidal _

/-- The inverse crossing on local modules is induced by the inverse crossing on carriers. -/
@[reassoc] theorem quotient_braiding_inv (M N : LocalModules A) :
    RightModules.tensorQuotient M.obj N.obj ≫ (forget A).map (β_ N M).inv =
      (β_ N.obj.A M.obj.A).inv ≫ RightModules.tensorQuotient N.obj M.obj := by
  apply (cancel_epi (β_ N.obj.A M.obj.A).hom).mp
  erw [Iso.hom_inv_id_assoc, ← Category.assoc, ← quotient_braiding A N M, Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id, (forget A).map_id, Category.comp_id]

/-- The negative convention descends the reverse crossing to local modules. -/
@[instance_reducible] def negativeLocalBraiding : BraidedCategory (Reverse A) := by
  let comm := RightModules.commutative_reverse A
  letI := reverseBraiding C
  letI := comm
  exact inferInstanceAs (BraidedCategory (LocalModules A))

attribute [local instance] negativeLocalBraiding

@[reassoc] theorem negativeQuotient_braiding (M N : Reverse A) :
    negativeQuotient A M N ≫ (V).map (β_ M N).hom =
      (β_ N.obj.A M.obj.A).inv ≫ negativeQuotient A N M := by
  let comm := RightModules.commutative_reverse A
  let := reverseBraiding C
  let := comm
  exact quotient_braiding A M N

/-- The identity on modules gives `(C_A⁰)ʳᵉᵛ ≌ (Cʳᵉᵛ)_A⁰` as braided tensor categories.
The tensorator identifies the two quotients and the crossing is induced by `c⁻¹`. -/
@[instance_reducible] def reverseEquivalenceBraided :
    letI := reverseBraiding (LocalModules A)
    (F).Braided := by
  letI : (F).Monoidal := reverseEquivalenceMonoidal A
  have cross := quotient_braiding_inv A
  letI := reverseBraiding (LocalModules A)
  refine { braided := ?_ }
  intro M N
  apply (V).map_injective
  have epi : Epi (μ (V) ((F).obj M) ((F).obj N)) := inferInstance
  rw [negativeForget_tensorator] at epi
  apply (cancel_epi (negativeQuotient A ((F).obj M) ((F).obj N))).mp
  rw [Functor.map_comp, Functor.map_comp]
  change _ ≫ (changeTensorCarrier A M N).hom ≫ _ = _ ≫ (V).map (β_ _ _).hom ≫ (changeTensorCarrier A N M).hom
  erw [negativeQuotient_changeTensor_assoc, cross, negativeQuotient_braiding_assoc, negativeQuotient_changeTensor]
  all_goals rfl

end LocalModules
end CatLib
