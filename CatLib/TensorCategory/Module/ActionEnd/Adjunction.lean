/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:55:05 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Projectives
public import Mathlib.CategoryTheory.Adjunction.Restrict

/-! # The adjunction for the action functor on a finite module category -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [FiniteMultitensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

include k in
private theorem orbit_additive (m : M) : (actionRight C m).Additive :=
  Functor.additive_of_preservesBinaryBiproducts _

instance action_additive : (action k C M).Additive where
  map_add {X Y} f g := by
    apply ObjectProperty.hom_ext
    exact NatTrans.ext (funext fun m => let := orbit_additive k C M m; (actionRight C m).map_add (f := f) (g := g))

instance action_linear : (action k C M).Linear k where
  map_smul f r := by
    apply ObjectProperty.hom_ext
    exact NatTrans.ext (funext fun m => (actionRight C m).map_smul r f)

variable [FiniteAbelianCategory k M]

/-- The action on a finite module category has a right adjoint even when
the target is enlarged to the full endofunctor category. -/
theorem raw_leftAdjoint : (curriedAction C M).IsLeftAdjoint := by
  apply Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top
  funext F
  apply propext
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨P,_,sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
  obtain ⟨Q,_,sepQ⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  have gen : GeneratesByFiniteSums Q := fun X =>
    ⟨_, _, FiniteRightAdjoint.epi_basisDesc k Q X sepQ⟩
  let : PreservesFiniteColimits (actionLeft M P) := (actionLeft_exact P).2
  let : FiniteDimensional k ((curriedAction C M).obj P ⟶ F) :=
    TensorPresentation.finiteDimensional_natTrans_of_generator k Q gen (actionLeft M P) F
  let : (curriedAction C M).Additive := {
    map_add {X Y} f g := NatTrans.ext (funext fun m => let := orbit_additive k C M m; (actionRight C m).map_add (f := f) (g := g)) }
  let : (curriedAction C M).Linear k := {
    map_smul f r := NatTrans.ext (funext fun m => (actionRight C m).map_smul r f) }
  let : PreservesFiniteColimits (curriedAction C M) :=
    preservesFiniteColimits_of_evaluation _ fun m =>
      inferInstanceAs (PreservesFiniteColimits (actionRight C m))
  obtain ⟨T, ⟨h⟩⟩ := FiniteRightAdjoint.representable_of_separator k (curriedAction C M) P sep F
  exact h.isRepresentable

/-- The right adjoint of Theorem 3.4. -/
def right : RightExactLinearFunctor k M M ⥤ C :=
  let := raw_leftAdjoint k C M
  (rightExactLinear k M M).ι ⋙ (curriedAction C M).rightAdjoint

def adj : action k C M ⊣ right k C M :=
  let := raw_leftAdjoint k C M
  (Adjunction.ofIsLeftAdjoint (curriedAction C M)).restrictFullyFaithful
    (Functor.FullyFaithful.id C) (rightExactLinear k M M).fullyFaithfulι
    (Iso.refl _) (Iso.refl _)

variable {C M}
variable {R : RightExactLinearFunctor k M M ⥤ C} (a : action k C M ⊣ R)

def homEquiv (X : C) (F : RightExactLinearFunctor k M M) :
    (X ⟶ R.obj F) ≃ₗ[k] (actionLeft M X ⟶ F.obj) := by
  let : (curriedAction C M).Additive :=
    inferInstanceAs (action k C M ⋙ (rightExactLinear k M M).ι).Additive
  let : (curriedAction C M).Linear k :=
    inferInstanceAs ((action k C M ⋙ (rightExactLinear k M M).ι).Linear k)
  let e : (X ⟶ R.obj F) →ₗ[k] (actionLeft M X ⟶ F.obj) :=
    { toFun f := (curriedAction C M).map f ≫ (a.counit.app F).hom
      map_add' f g := by rw [Functor.map_add, Preadditive.add_comp]
      map_smul' r f := by rw [Functor.map_smul, Linear.smul_comp]; rfl }
  exact LinearEquiv.ofBijective e ((a.homEquiv X F).symm.trans
    ((rightExactLinear k M M).fullyFaithfulι.homEquiv)).bijective

omit [FiniteAbelianCategory k M] in
theorem homEquiv_app (X : C) (F : RightExactLinearFunctor k M M) (f : X ⟶ R.obj F) (m : M) :
    (homEquiv k a X F f).app m = (f ⊵ₗ m) ≫ (a.counit.app F).hom.app m := rfl

end CatLib.ActionEnd
