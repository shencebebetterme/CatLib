module

public import CatLib.TensorCategory.Module.RegularModuleFunctors
public import CatLib.TensorCategory.FiniteTensor
public import CatLib.CategoryTheory.Monoidal.Duality.TensorAdjoints

/-! # The dual of the regular module category

Right translation gives the linear tensor equivalence
`Cᴹᵒᵖ ≌ Fun_C(C,C)` of EGNO §7.12. Its tensorator at `m` is the
associator `(m ⊗ Y) ⊗ X ≅ m ⊗ (Y ⊗ X)`.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear
set_option backward.isDefEq.respectTransparency false

universe v u
variable (k : Type*) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

namespace ModuleFunctor

/-- Right translation by `X` is the right-exact linear module functor `m ↦ m ⊗ X`. -/
def regularExactAction : C ⥤ RightExactModuleFunctor C C C k :=
  (rightExactModuleFunctor C C C k).lift (regularAction C C) fun X =>
    ⟨inferInstanceAs (PreservesFiniteColimits (tensorRight X)),
     inferInstanceAs ((tensorRight X).Linear k)⟩

instance : (regularExactAction k C).IsEquivalence := by
  let e := regularEquivalence C C
  let : (regularAction C C).Full := e.fullyFaithfulInverse.full
  let : (regularAction C C).Faithful := e.fullyFaithfulInverse.faithful
  refine { full := ?_, faithful := ?_, essSurj := ⟨?_⟩ }
  · unfold regularExactAction
    infer_instance
  · unfold regularExactAction
    infer_instance
  · intro F
    exact ⟨F.obj.toFunctor.obj (𝟙_ C), ⟨ObjectProperty.isoMk _ (regularComparison F.obj)⟩⟩

/-- Evaluation at the tensor unit inverts the regular dual comparison
`X ↦ (− ⊗ X)`. Composition of endofunctors reverses the order of `X,Y`. -/
def regularDualEquivalence : Cᴹᵒᵖ ≌ DualModuleCategory C C k :=
  (unmopEquiv C).trans ((regularExactAction k C).asEquivalence.trans (mopEquiv _))

attribute [local instance] endofunctorMonoidalCategory

/-- The regular comparison sends the unit to right translation by the unit via `ρ⁻¹`. -/
def regularUnitIso : 𝟙_ (RightExactModuleFunctor C C C k) ≅
    (regularExactAction k C).obj (𝟙_ C) := by
  let e : (id C C).toFunctor ≅ (actionRightModuleFunctor (C := C) (𝟙_ C)).toFunctor := Functor.Monoidal.εIso (tensoringRight C)
  have h : IsModuleNatTrans C (F := (id C C).toFunctor)
      (G := (actionRightModuleFunctor (C := C) (𝟙_ C)).toFunctor) e.hom := by
    intro X m
    change 𝟙 _ ≫ (ρ_ (X ⊗ m)).inv = X ◁ (ρ_ m).inv ≫ (α_ X m _).inv
    monoidal
  exact ObjectProperty.isoMk _ (isoMk e h (h.inv e))

/-- The tensorator for consecutive right translations has components `α_{m,X,Y}`. -/
def regularTensorIso (X Y : C) :
    (regularExactAction k C).obj X ⊗ (regularExactAction k C).obj Y ≅
      (regularExactAction k C).obj (X ⊗ Y) := by
  let e : ((actionRightModuleFunctor (C := C) X).comp (actionRightModuleFunctor Y)).toFunctor ≅
      (actionRightModuleFunctor (C := C) (X ⊗ Y)).toFunctor := Functor.Monoidal.μIso (tensoringRight C) X Y
  have h : IsModuleNatTrans C
      (F := ((actionRightModuleFunctor (C := C) X).comp (actionRightModuleFunctor Y)).toFunctor)
      (G := (actionRightModuleFunctor (C := C) (X ⊗ Y)).toFunctor) e.hom := by
    intro Z m
    change ((α_ Z (m ⊗ X) Y).inv ≫ (α_ Z m X).inv ▷ Y) ≫ (α_ (Z ⊗ m) X Y).hom =
      Z ◁ (α_ m X Y).hom ≫ (α_ Z m (X ⊗ Y)).inv
    monoidal
  exact ObjectProperty.isoMk _ (isoMk e h (h.inv e))

instance : (regularDualEquivalence k C).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := (regularUnitIso k C).mop
    μIso X Y := (regularTensorIso k C Y.unmop X.unmop).mop
    μIso_hom_natural_left := by
      intro X Y f Z
      apply Quiver.Hom.unmop_inj
      apply ObjectProperty.hom_ext
      apply Hom.ext
      ext m
      change (m ⊗ Z.unmop) ◁ f.unmop ≫ (α_ m Z.unmop Y.unmop).hom =
        (α_ m Z.unmop X.unmop).hom ≫ m ◁ Z.unmop ◁ f.unmop
      simp
    μIso_hom_natural_right := by
      intro X Y Z f
      apply Quiver.Hom.unmop_inj
      apply ObjectProperty.hom_ext
      apply Hom.ext
      ext m
      change (m ◁ f.unmop) ▷ Z.unmop ≫ (α_ m Y.unmop Z.unmop).hom =
        (α_ m X.unmop Z.unmop).hom ≫ m ◁ (f.unmop ▷ Z.unmop)
      simp
    associativity := by
      intro X Y Z
      apply Quiver.Hom.unmop_inj
      apply ObjectProperty.hom_ext
      apply Hom.ext
      ext m
      change (α_ (m ⊗ Z.unmop) Y.unmop X.unmop).hom ≫
        (α_ m Z.unmop (Y.unmop ⊗ X.unmop)).hom ≫ m ◁ (α_ Z.unmop Y.unmop X.unmop).inv =
        𝟙 _ ≫ (α_ m Z.unmop Y.unmop).hom ▷ X.unmop ≫ (α_ m (Z.unmop ⊗ Y.unmop) X.unmop).hom
      monoidal
    left_unitality := by
      intro X
      apply Quiver.Hom.unmop_inj
      apply ObjectProperty.hom_ext
      apply Hom.ext
      ext m
      change 𝟙 _ = (ρ_ (m ⊗ X.unmop)).inv ≫ (α_ m X.unmop _).hom ≫ m ◁ (ρ_ X.unmop).hom
      monoidal
    right_unitality := by
      intro X
      apply Quiver.Hom.unmop_inj
      apply ObjectProperty.hom_ext
      apply Hom.ext
      ext m
      change 𝟙 _ = (ρ_ m).inv ▷ X.unmop ≫ (α_ m _ X.unmop).hom ≫ m ◁ (λ_ X.unmop).hom
      monoidal }

end ModuleFunctor

/-- The regular comparison realizes a linear tensor equivalence
`Cᴹᵒᵖ ≃⊗ Fun_C(C,C)`, with `f` acting at `m` as `m ◁ f`. -/
def regularMoritaDualEquivalence : MoritaDualEquivalence (C := C) (D := C) k C where
  equiv := ModuleFunctor.regularDualEquivalence k C
  linear r f g m := by change m ◁ (r • f + g) = r • (m ◁ f) + m ◁ g; simp

/-- Right translations exhibit categorical Morita reflexivity, `C ∼ C`. -/
theorem areCategoricallyMoritaEquivalent_refl [LocallyFinite k C] :
    AreCategoricallyMoritaEquivalent.{u,v} k C C := by
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_,
    ⟨regularMoritaDualEquivalence k C⟩⟩
  · exact {
      additive_left X := inferInstanceAs (tensorLeft X).Additive
      linear_left X := inferInstanceAs ((tensorLeft X).Linear k)
      linear_right X := inferInstanceAs ((tensorRight X).Linear k)
      leftExact_right X := by
        let := (tensorRightAdjunction (ᘁX) X).isRightAdjoint
        exact inferInstanceAs (PreservesFiniteLimits (tensorRight X))
      rightExact_right X := inferInstanceAs (PreservesFiniteColimits (tensorRight X)) }
  · intro P hP m
    exact projective_tensor_right P m

end CatLib
