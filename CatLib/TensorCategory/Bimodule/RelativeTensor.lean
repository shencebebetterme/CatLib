/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1447.
-/
module

public import CatLib.TensorCategory.Bimodule.Basic
public import CatLib.TensorCategory.Module.BimoduleBaseChange

@[expose] public section
/-!
# The quotient morphism onto a tensor product of bimodules

The balanced projection of the relative tensor product also determines
the action of whiskering on morphisms. We use this to prove linearity
of precomposition and postcomposition in the bicategory of algebras.
-/

open CatLib.Bimodule
universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The quotient morphism onto the tensor product over the middle algebra coequalizes the two
actions of the middle algebra. -/
theorem tensorProjection_condition {R S T : Mon C} (M : Bimod R S) (N : Bimod S T) :
    M.actRight ▷ N.X ≫ tensorProjection M N = (α_ _ _ _).hom ≫ M.X ◁ N.actLeft ≫ tensorProjection M N :=
  (coequalizer.condition _ _).trans (Category.assoc _ _ _)

/-- A morphism out of the tensor product over the middle algebra, from a morphism out of the
tensor product of the underlying objects that coequalizes the two actions. -/
noncomputable def tensorDesc {R S T : Mon C} (M : Bimod R S) (N : Bimod S T) {W : C}
    (h : M.X ⊗ N.X ⟶ W)
    (wh : M.actRight ▷ N.X ≫ h = (α_ _ _ _).hom ≫ M.X ◁ N.actLeft ≫ h) :
    (M.tensorBimod N).X ⟶ W :=
  coequalizer.desc h (wh.trans (Category.assoc _ _ _).symm)

/-- The factorisation through the quotient morphism. -/
@[reassoc (attr := simp)]
theorem tensorProjection_tensorDesc {R S T : Mon C} (M : Bimod R S) (N : Bimod S T) {W : C}
    (h : M.X ⊗ N.X ⟶ W)
    (wh : M.actRight ▷ N.X ≫ h = (α_ _ _ _).hom ≫ M.X ◁ N.actLeft ≫ h) :
    tensorProjection M N ≫ tensorDesc M N h wh = h :=
  coequalizer.π_desc _ _

/-- The quotient morphism stays an epimorphism under tensoring with an object on the left. -/
scoped instance epi_whiskerLeft_tensorProjection {R S T : Mon C} (M : Bimod R S) (N : Bimod S T) (Z : C) :
    Epi (Z ◁ tensorProjection M N) :=
  inferInstanceAs (Epi ((tensorLeft Z).map
    (coequalizer.π (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft))))

/-- The quotient morphism stays an epimorphism under tensoring with an object on the right. -/
scoped instance epi_tensorProjection_whiskerRight {R S T : Mon C} (M : Bimod R S) (N : Bimod S T) (Z : C) :
    Epi (tensorProjection M N ▷ Z) :=
  inferInstanceAs (Epi ((tensorRight Z).map
    (coequalizer.π (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft))))

/-- Upgrade an isomorphism of carriers to an isomorphism of bimodules
by testing compatibility on the two outer actions before descent. -/
noncomputable def tensorIsoOfProjection {R S T : Mon C} (M : Bimod R S) (N : Bimod S T)
    (F : Bimod R T) (c : M.X ⊗ N.X ⟶ F.X) (f : (M.tensorBimod N).X ≅ F.X)
    (hf : tensorProjection M N ≫ f.hom = c)
    (hcl : (α_ R.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ c = R.X ◁ c ≫ F.actLeft)
    (hcr : (α_ M.X N.X T.X).hom ≫ M.X ◁ N.actRight ≫ c = c ▷ T.X ≫ F.actRight) :
    M.tensorBimod N ≅ F := by
  refine isoOfIso f ?_ ?_
  · rw [← cancel_epi (R.X ◁ tensorProjection M N), tensorProjection_left_assoc,
      hf, ← whiskerLeft_comp_assoc, hf, hcl]
  · rw [← cancel_epi (tensorProjection M N ▷ T.X), tensorProjection_right_assoc,
      hf, ← comp_whiskerRight_assoc, hf, hcr]

/-- Any compatible coequalizer of the two actions represents the relative tensor product. -/
noncomputable def tensorIsoOfCoequalizer {R S T : Mon C} (M : Bimod R S) (N : Bimod S T)
    (F : Bimod R T) (c : M.X ⊗ N.X ⟶ F.X)
    (hb : M.actRight ▷ N.X ≫ c = ((α_ M.X S.X N.X).hom ≫ M.X ◁ N.actLeft) ≫ c)
    (hc : IsColimit (Cofork.ofπ c hb))
    (hl : R.X ◁ c ≫ F.actLeft = (α_ R.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ c)
    (hr : c ▷ T.X ≫ F.actRight = (α_ M.X N.X T.X).hom ≫ M.X ◁ N.actRight ≫ c) :
    M.tensorBimod N ≅ F :=
  tensorIsoOfProjection M N F c ((colimit.isColimit (parallelPair (M.actRight ▷ N.X)
    ((α_ M.X S.X N.X).hom ≫ M.X ◁ N.actLeft))).coconePointUniqueUpToIso hc)
    (IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one) hl.symm hr.symm

/-- Left whiskering of a bimodule map, on the quotient morphism. -/
@[reassoc]
theorem tensorProjection_whiskerLeft_hom {R S T : Mon C} (M : Bimod R S) {N N' : Bimod S T}
    (f : N ⟶ N') : tensorProjection M N ≫ (whiskerLeft M f).hom = M.X ◁ f.hom ≫ tensorProjection M N' :=
  (ι_colimMap _ WalkingParallelPair.one).trans rfl

/-- Right whiskering of a bimodule map, on the quotient morphism. -/
@[reassoc]
theorem tensorProjection_whiskerRight_hom {R S T : Mon C} {M M' : Bimod R S} (f : M ⟶ M')
    (N : Bimod S T) : tensorProjection M N ≫ (whiskerRight f N).hom = f.hom ▷ N.X ≫ tensorProjection M' N :=
  (ι_colimMap _ WalkingParallelPair.one).trans rfl


attribute [local instance] Bimod.monBicategory

/-- Precomposition in the bicategory of bimodules. -/
noncomputable abbrev tensorLeftFunctor {R S : Mon C} (M : Bimod R S) (T : Mon C) :
    Bimod S T ⥤ Bimod R T := Bicategory.precomp T (show R ⟶ S from M)

/-- Postcomposition in the bicategory of bimodules. -/
noncomputable abbrev tensorRightFunctor {S T : Mon C} (N : Bimod S T) (R : Mon C) :
    Bimod R S ⥤ Bimod R T := Bicategory.postcomp R (show S ⟶ T from N)

section Linear

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

variable [Preadditive C] [MonoidalPreadditive C]

/-- Tensoring on the left with a bimodule is additive. -/
instance tensorLeftFunctor_additive {R S : Mon C} (M : Bimod R S) (T : Mon C) :
    (tensorLeftFunctor M T).Additive where
  map_add {X Y f g} := by
    apply hom_ext
    change (whiskerLeft M (f + g)).hom = (whiskerLeft M f).hom + (whiskerLeft M g).hom
    rw [← cancel_epi (tensorProjection M X), Preadditive.comp_add, tensorProjection_whiskerLeft_hom,
      tensorProjection_whiskerLeft_hom, tensorProjection_whiskerLeft_hom, ← Preadditive.add_comp]
    exact congrArg (· ≫ _) (MonoidalPreadditive.whiskerLeft_add ..)

/-- Tensoring on the right with a bimodule is additive. -/
instance tensorRightFunctor_additive {S T : Mon C} (N : Bimod S T) (R : Mon C) :
    (tensorRightFunctor N R).Additive where
  map_add {X Y f g} := by
    apply hom_ext
    change (whiskerRight (f + g) N).hom = (whiskerRight f N).hom + (whiskerRight g N).hom
    rw [← cancel_epi (tensorProjection X N), Preadditive.comp_add, tensorProjection_whiskerRight_hom,
      tensorProjection_whiskerRight_hom, tensorProjection_whiskerRight_hom, ← Preadditive.add_comp]
    exact congrArg (· ≫ _) (MonoidalPreadditive.add_whiskerRight ..)

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Tensoring on the left with a bimodule is linear. -/
instance tensorLeftFunctor_linear {R S : Mon C} (M : Bimod R S) (T : Mon C) :
    (tensorLeftFunctor M T).Linear k where
  map_smul {X Y} f r := by
    apply hom_ext
    change (whiskerLeft M (r • f)).hom = r • (whiskerLeft M f).hom
    rw [← cancel_epi (tensorProjection M X), Linear.comp_smul, tensorProjection_whiskerLeft_hom,
      tensorProjection_whiskerLeft_hom, ← Linear.smul_comp]
    exact congrArg (· ≫ _) (MonoidalLinear.whiskerLeft_smul ..)

/-- Tensoring on the right with a bimodule is linear. -/
instance tensorRightFunctor_linear {S T : Mon C} (N : Bimod S T) (R : Mon C) :
    (tensorRightFunctor N R).Linear k where
  map_smul {X Y} f r := by
    apply hom_ext
    change (whiskerRight (r • f) N).hom = r • (whiskerRight f N).hom
    rw [← cancel_epi (tensorProjection X N), Linear.comp_smul, tensorProjection_whiskerRight_hom,
      tensorProjection_whiskerRight_hom, ← Linear.smul_comp]
    exact congrArg (· ≫ _) (MonoidalLinear.smul_whiskerRight ..)

end Linear

end Bimod
