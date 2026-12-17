/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:44:31 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.CentralModules
public import CatLib.TensorCategory.Condensation.TensorQuotient

/-! # Relative tensor product over a commutative central algebra

Bimodules with left action induced by the half-braiding form a full
monoidal subcategory. This gives the category of right modules its
tensor product `M ⊗_A N` and the forgetful functor its lax monoidal
structure. Its tensorator is the coequalizer of the two middle actions.

The construction extends the braided setting of
`CatLib.TensorCategory.Condensation.ModuleTensor`. The monoidal instance
is scoped so that a chosen central structure is only used on request.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralMonObj
open CategoryTheory MonoidalCategory MonObj Limits
open RightModules (ofAction action)
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
variable (A : Mon C) [CentralMonObj A.X]

/-- The bimodules whose left action is determined by their right action via `λ = ρ ∘ c`. -/
def inducedLeft : ObjectProperty (Bimod A A) :=
  fun P => P.actLeft = ((crossing A.X).β P.X).hom ≫ P.actRight

/-- Forget the induced left action to recover an ordinary right module. -/
def forgetInducedLeft : (inducedLeft A).FullSubcategory ⥤ RightModules A.X where
  obj P := ofAction { act := P.obj.actRight, unit := P.obj.actRight_one, assoc := P.obj.right_assoc }
  map f := { f := f.hom.hom, h := f.hom.right_act_hom.symm }

/-- Equivalence between right modules and bimodules satisfying `λ = ρ ∘ c`. -/
def inducedLeftEquivalence : (inducedLeft A).FullSubcategory ≌ RightModules A.X :=
  CategoryTheory.Equivalence.mk' (forgetInducedLeft A)
    (ObjectProperty.lift _ (toBimod A) (fun _ => rfl))
    (NatIso.ofComponents (fun P => (inducedLeft A).isoMk (Bimod.isoOfIso (Iso.refl P.obj.X)
      (by simpa [inducedLeft, forgetInducedLeft, toBimod, bimodule, ofAction, action,
            leftAction] using P.property)
      (by simp [forgetInducedLeft, toBimod, bimodule, ofAction])))
      (by intro P Q f; apply ObjectProperty.hom_ext; apply Bimod.hom_ext
          exact (Category.comp_id f.hom.hom).trans (Category.id_comp f.hom.hom).symm))
    (NatIso.ofComponents (fun M => Monad.Algebra.isoMk (Iso.refl M.A) (by simp [forgetInducedLeft,
      toBimod, bimodule, ofAction]))
      (by intro M N f; ext; exact (Category.comp_id _).trans (Category.id_comp _).symm))

    (fun P => Monad.Algebra.Hom.ext (Category.id_comp (𝟙 P.obj.X)))

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

instance : (inducedLeft A).IsMonoidal where
  prop_unit := (comm (A := A.X)).symm
  prop_tensor P Q hP hQ := by
    change P.actLeft = _ at hP
    change Q.actLeft = _ at hQ
    change Bimod.TensorBimod.actLeft P Q =
      ((crossing A.X).β (Bimod.TensorBimod.X P Q)).hom ≫ Bimod.TensorBimod.actRight P Q
    let p : P.X ⊗ Q.X ⟶ Bimod.TensorBimod.X P Q :=
      coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft)
    apply (cancel_epi ((tensorLeft A.X).map p)).mp
    change A.X ◁ p ≫ _ = A.X ◁ p ≫ _
    rw [Bimod.TensorBimod.whiskerLeft_π_actLeft, HalfBraiding.naturality_assoc,
      Bimod.TensorBimod.π_tensor_id_actRight, HalfBraiding.monoidal, hP]
    simp only [comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
    have bal : P.actRight ▷ Q.X ≫ p = ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft) ≫ p :=
      coequalizer.condition _ _
    simpa only [Category.assoc, hQ, whiskerLeft_comp] using
      (congrArg (fun f => (α_ A.X P.X Q.X).inv ≫ ((crossing A.X).β P.X).hom ▷ Q.X ≫ f) bal)

/-- The tensor product in `C_A` is `M ⊗_A N`, with the algebra acting on the right of `N`.
Its tensor unit is the regular right module `(A, μ)`. -/
scoped instance monoidal {R : C} [MonObj R] [CentralMonObj R] : MonoidalCategory (RightModules R) :=
  Monoidal.transport (inducedLeftEquivalence (Mon.mk R))

/-- The underlying carrier of the tensor unit of `C_A` is `A`. -/
@[simp] theorem unit_carrier : (𝟙_ (RightModules A.X)).A = A.X := rfl

/-- The action on the tensor unit of `C_A` is the multiplication `μ : A ⊗ A ⟶ A`. -/
@[simp] theorem unit_action : (𝟙_ (RightModules A.X)).a = μ[A.X] := rfl

/-- The central bimodule lift sends `M ⊗_A N` to the bimodule tensor product
of the lifts. Its tensor structure is inherited from the full monoidal subcategory. -/
instance toBimodMonoidal : (toBimod A).Monoidal :=
  inferInstanceAs (((Monoidal.equivalenceTransported (inducedLeftEquivalence A)).inverse ⋙
    (inducedLeft A).ι).Monoidal)

variable {A}

/-- The forgetful functor `C_A ⥤ C` is lax monoidal, with unit `η` and tensorator `q`. -/
scoped instance forgetLaxMonoidal {R : C} [MonObj R] [CentralMonObj R] :
    (rightModuleMonad R).forget.LaxMonoidal := by
  let B := Mon.mk R
  let : (toBimod B).Monoidal := toBimodMonoidal B
  let : (Bimod.forget B (B := B)).LaxMonoidal := inferInstance
  exact inferInstanceAs (((toBimod B) ⋙ Bimod.forget B).LaxMonoidal)

variable {R : C} [MonObj R] [CentralMonObj R] (M N : RightModules R)

/-- The canonical quotient `M ⊗ N ⟶ U(M ⊗_A N)`. -/
def tensorQuotient : M.A ⊗ N.A ⟶ (M ⊗ N).A :=
  coequalizer.π (M.a ▷ N.A) ((α_ M.A R N.A).hom ≫ M.A ◁ (leftAction N.action))

/-- The tensorator of the forgetful functor is precisely the coequalizer projection. -/
@[simp] theorem forget_tensorator :
    Functor.LaxMonoidal.μ (rightModuleMonad R).forget M N = tensorQuotient M N := by
  change tensorQuotient M N ≫ (𝟙 _ ≫ 𝟙 _) = _
  simp

instance : Epi (tensorQuotient M N) := coequalizer.π_epi ..
instance (X : C) : Epi (X ◁ tensorQuotient M N) :=
  inferInstanceAs (Epi ((tensorLeft X).map (coequalizer.π _ _)))
instance (X : C) : Epi (tensorQuotient M N ▷ X) :=
  inferInstanceAs (Epi ((tensorRight X).map (coequalizer.π _ _)))

/-- A balanced arrow `f : M ⊗ N ⟶ T` descends uniquely through `q_{M,N}`. -/
def tensorDesc {T : C} (f : M.A ⊗ N.A ⟶ T)
    (bal : M.a ▷ N.A ≫ f = (α_ M.A R N.A).hom ≫ M.A ◁ (leftAction N.action) ≫ f) :
    (M ⊗ N).A ⟶ T :=
  coequalizer.desc (f := M.a ▷ N.A) (g := (α_ M.A R N.A).hom ≫ M.A ◁ (leftAction N.action))
    f (by simpa only [Category.assoc] using bal)

@[reassoc (attr := simp)] theorem tensorQuotient_desc {T : C} (f : M.A ⊗ N.A ⟶ T) (bal) :
    tensorQuotient M N ≫ tensorDesc M N f bal = f := coequalizer.π_desc ..

@[reassoc] theorem tensorQuotient_balanced :
    M.a ▷ N.A ≫ tensorQuotient M N =
      (α_ M.A R N.A).hom ≫ M.A ◁ (leftAction N.action) ≫ tensorQuotient M N := by
  simpa only [Category.assoc, tensorQuotient] using coequalizer.condition (M.a ▷ N.A)
    ((α_ M.A R N.A).hom ≫ M.A ◁ (leftAction N.action))

@[reassoc] theorem tensorQuotient_action :
    tensorQuotient M N ▷ R ≫ (M ⊗ N).a =
      (α_ M.A N.A R).hom ≫ M.A ◁ N.a ≫ tensorQuotient M N :=
  Bimod.TensorBimod.π_tensor_id_actRight (bimodule (Mon.mk R) M) (bimodule (Mon.mk R) N)

end CatLib.CentralMonObj
