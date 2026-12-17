/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:13:25 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.ModuleTensor

/-! # The tensor quotient as a lax tensorator

The forgetful functor on bimodules has structure maps `M ⊗ N ⟶ M ⊗_A N`.
Their associativity is the universal property of the iterated coequalizer.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] (A : Mon C)
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The quotient `q : M ⊗ N ⟶ M ⊗_A N` of the two middle actions. -/
abbrev bimoduleTensorQuotient (M N : Bimod A A) : M.X ⊗ N.X ⟶ (M ⊗ N).X :=
  coequalizer.π (M.actRight ▷ N.X) ((α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft)

instance : (Bimod.forget (A := A) (B := A)).LaxMonoidal where
  ε := η[A.X]
  «μ» := bimoduleTensorQuotient A
  μ_natural_left f N := by
    symm
    change colimit.ι _ WalkingParallelPair.one ≫ colimMap _ = _
    rw [ι_colimMap]
    rfl
  μ_natural_right M f := by
    symm
    change colimit.ι _ WalkingParallelPair.one ≫ colimMap _ = _
    rw [ι_colimMap]
    rfl
  associativity M N P := by
    change _ ≫ coequalizer.π _ _ ≫ coequalizer.desc _ _ = _
    rw [coequalizer.π_desc]
    apply π_tensor_id_preserves_coequalizer_inv_desc
  left_unitality M := by
    change _ = _ ≫ coequalizer.π _ _ ≫ coequalizer.desc _ _
    rw [coequalizer.π_desc]
    exact M.one_actLeft.symm
  right_unitality M := by
    change _ = _ ≫ coequalizer.π _ _ ≫ coequalizer.desc _ _
    rw [coequalizer.π_desc]
    exact M.actRight_one.symm

variable [BraidedCategory C] [IsCommMonObj A.X]

/-- The positive bimodule lift sends `M ⊗_A N` to the bimodule tensor product
of the lifts. Its tensor structure is inherited from the full monoidal subcategory. -/
instance toBraidedBimodMonoidal : (RightModules.toBraidedBimod A).Monoidal :=
  inferInstanceAs (((Monoidal.equivalenceTransported (RightModules.inducedLeftEquivalence A)).inverse ⋙
    (RightModules.inducedLeft A).ι).Monoidal)

namespace RightModules
variable {A}

/-- The forgetful functor `C_A ⥤ C` is lax monoidal, with unit `η` and tensorator `q`. -/
instance forgetLaxMonoidal {R : C} [MonObj R] [IsCommMonObj R] :
    (rightModuleMonad R).forget.LaxMonoidal := by
  let B := Mon.mk R
  let : IsCommMonObj B.X := ‹IsCommMonObj R›
  let : (toBraidedBimod B).Monoidal := toBraidedBimodMonoidal B
  let : (Bimod.forget B (B := B)).LaxMonoidal := inferInstance
  exact inferInstanceAs (((toBraidedBimod B) ⋙ Bimod.forget B).LaxMonoidal)

variable {R : C} [MonObj R] [IsCommMonObj R] (M N : RightModules R)

/-- The canonical quotient `M ⊗ N ⟶ U(M ⊗_A N)`. -/
def tensorQuotient : M.A ⊗ N.A ⟶ (M ⊗ N).A :=
  coequalizer.π (M.a ▷ N.A) ((α_ M.A R N.A).hom ≫ M.A ◁ N.action.braidedLeftAction)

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
    (bal : M.a ▷ N.A ≫ f = (α_ M.A R N.A).hom ≫ M.A ◁ N.action.braidedLeftAction ≫ f) :
    (M ⊗ N).A ⟶ T :=
  coequalizer.desc (f := M.a ▷ N.A) (g := (α_ M.A R N.A).hom ≫ M.A ◁ N.action.braidedLeftAction)
    f (by simpa only [Category.assoc] using bal)

@[reassoc (attr := simp)] theorem tensorQuotient_desc {T : C} (f : M.A ⊗ N.A ⟶ T) (bal) :
    tensorQuotient M N ≫ tensorDesc M N f bal = f := coequalizer.π_desc ..

@[reassoc] theorem tensorQuotient_balanced :
    M.a ▷ N.A ≫ tensorQuotient M N =
      (α_ M.A R N.A).hom ≫ M.A ◁ N.action.braidedLeftAction ≫ tensorQuotient M N := by
  simpa only [Category.assoc, tensorQuotient] using coequalizer.condition (M.a ▷ N.A)
    ((α_ M.A R N.A).hom ≫ M.A ◁ N.action.braidedLeftAction)

@[reassoc] theorem tensorQuotient_action :
    tensorQuotient M N ▷ R ≫ (M ⊗ N).a =
      (α_ M.A N.A R).hom ≫ M.A ◁ N.a ≫ tensorQuotient M N :=
  Bimod.TensorBimod.π_tensor_id_actRight (braidedBimodule (Mon.mk R) M) (braidedBimodule (Mon.mk R) N)

end RightModules
end CatLib
