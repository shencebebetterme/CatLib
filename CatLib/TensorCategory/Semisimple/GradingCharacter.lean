/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:45:43 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.Grading
public import CatLib.CategoryTheory.Linear.SchurIso
public import CatLib.CategoryTheory.Monoidal.TensorDefect
public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso
public import CatLib.FusionCategory.Center.IdentityAutBasic

/-! # Tensor automorphisms and the universal grading group (EGNO 4.14.3)

Evaluate a tensor automorphism on each simple. By Schur's lemma the value is
a scalar, and naturality on a simple summand of a tensor product gives the
grading relation. In the reverse direction extend the assigned scalars by
semisimplicity and check the tensor square on simple pairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorIdentityAut
open CategoryTheory MonoidalCategory GrothendieckRing
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsTensorCategory k C]
  (ss : ∀ X : C, IsFiniteSemisimple X)
local notation "U" => semisimpleUniversalGradingGroup k C
local notation "d" => semisimpleUniversalGrading k C

/-- Scalar of a tensor automorphism on a simple representative. -/
def simpleScalar (s : TensorIdentityAut C) (i : SimpleClass C) : kˣ :=
  (exists_unit_smul_id (split_of_isAlgClosed C k i.rep) (asIso (s.app i.rep))).choose

theorem simpleScalar_spec (s : TensorIdentityAut C) (i : SimpleClass C) :
    s.app i.rep = (s.simpleScalar k i : k) • 𝟙 i.rep :=
  (exists_unit_smul_id (split_of_isAlgClosed C k i.rep) (asIso (s.app i.rep))).choose_spec

omit [IsAlgClosed k] in
private theorem tensor_scalars (X Y : C) (a b : k) :
    (a • 𝟙 X) ⊗ₘ (b • 𝟙 Y) = (a * b) • 𝟙 (X ⊗ Y) := by
  simp [tensorHom_def, Linear.comp_smul, smul_smul, mul_comm]

/-- A nonzero map from the simple l to i ⊗ j forces the scalar at l to be
the product of the two scalars. -/
theorem simpleScalar_tensor (s : TensorIdentityAut C) (i j l : SimpleClass C)
    {f : l.rep ⟶ i.rep ⊗ j.rep} (hf : f ≠ 0) :
    s.simpleScalar k l = s.simpleScalar k i * s.simpleScalar k j := by
  have e := s.naturality f
  rw [s.app_tensor, s.simpleScalar_spec k i, s.simpleScalar_spec k j, s.simpleScalar_spec k l,
    tensor_scalars, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] at e
  exact Units.ext (smul_left_injective k hf e.symm)

/-- The grading of the simple basis associated to a tensor automorphism. -/
def scalarGrading (s : TensorIdentityAut C) : SemisimpleGrading k C kˣ where
  degree := s.simpleScalar k
  mul_degree i j l h := by
    obtain ⟨f, hf⟩ := (composition_coeff_ne_zero_iff k ss i j l).mp h
    exact s.simpleScalar_tensor k i j l hf

/-- The universal property promotes the scalar grading to a character. -/
def character (s : TensorIdentityAut C) : U →* kˣ :=
  (s.scalarGrading k ss).lift _

@[simp] theorem character_degree (s : TensorIdentityAut C) (i : SimpleClass C) :
    s.character k ss ((d).degree i) = s.simpleScalar k i :=
  (s.scalarGrading k ss).lift_degree _ i

/-- A unit scalar acts by an invertible endomorphism on any object. -/
def scalarIso (a : kˣ) (X : C) : X ≅ X where
  hom := (a : k) • 𝟙 X
  inv := ((a⁻¹ : kˣ) : k) • 𝟙 X
  hom_inv_id := by simp [Linear.comp_smul, smul_smul]
  inv_hom_id := by simp [Linear.comp_smul, smul_smul]

/-- The natural automorphism whose restriction to the degree g summand is χ(g). -/
def isoOfCharacter (χ : U →* kˣ) : 𝟭 C ≅ 𝟭 C :=
  Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k) ss (𝟭 C) (𝟭 C)
    (fun i => scalarIso k (χ ((d).degree i)) i.rep)

theorem isoOfCharacter_app (χ : U →* kˣ) (i : SimpleClass C) :
    (isoOfCharacter k ss χ).hom.app i.rep = (χ ((d).degree i) : k) • 𝟙 i.rep :=
  Semisimple.isoOfSimpleComponents_hom_app k (split_of_isAlgClosed C k) ss (𝟭 C) (𝟭 C)
    (fun j => scalarIso k (χ ((d).degree j)) j.rep) i

/-- The tensor square commutes on simples, so it commutes on every object. -/
instance isoOfCharacter_isMonoidal (χ : U →* kˣ) :
    (isoOfCharacter k ss χ).hom.IsMonoidal := by
  let e := isoOfCharacter k ss χ
  apply isMonoidal_of_simple_pairs ss
  intro i j
  change 𝟙 _ ≫ e.hom.app (i.rep ⊗ j.rep) =
    (e.hom.app i.rep ⊗ₘ e.hom.app j.rep) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  apply Semisimple.map_ext_simple (𝟭 C) (ss (i.rep ⊗ j.rep))
  intro l f
  rw [e.hom.naturality]
  change e.hom.app l.rep ≫ f = f ≫ (e.hom.app i.rep ⊗ₘ e.hom.app j.rep)
  by_cases hf : f = 0
  · simp [hf]
  have rel := (d).mul_degree i j l ((composition_coeff_ne_zero_iff k ss i j l).mpr ⟨f, hf⟩)
  dsimp only [e]
  rw [isoOfCharacter_app, isoOfCharacter_app, isoOfCharacter_app, tensor_scalars, rel,
    map_mul, Units.val_mul]
  erw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.id_comp]

/-- Extend a character to a monoidal automorphism of the identity functor. -/
def ofCharacter (χ : U →* kˣ) : TensorIdentityAut C :=
  ⟨Aut.of (isoOfCharacter k ss χ), isoOfCharacter_isMonoidal k ss χ⟩

@[simp] theorem ofCharacter_app (χ : U →* kˣ) (i : SimpleClass C) :
    (ofCharacter k ss χ).app i.rep = (χ ((d).degree i) : k) • 𝟙 i.rep :=
  isoOfCharacter_app k ss χ i

/-- EGNO 4.14.3. The canonical group isomorphism Aut⊗(id_C) ≃ Hom(U_C,kˣ). -/
def characterEquiv : TensorIdentityAut C ≃* (U →* kˣ) where
  toFun := character k ss
  invFun := ofCharacter k ss
  left_inv s := by
    apply ext
    intro X
    apply Semisimple.map_ext_simple (𝟭 C) (ss X)
    intro i f
    change f ≫ (ofCharacter k ss (s.character k ss)).app X = f ≫ s.app X
    rw [naturality, naturality, ofCharacter_app, character_degree, s.simpleScalar_spec k i]
  right_inv χ := by
    apply MonoidHom.ext
    intro g
    obtain ⟨i, rfl⟩ := semisimpleUniversalGrading_faithful k ss g
    rw [character_degree]
    apply Units.ext
    apply smul_left_injective k (id_nonzero i.rep)
    dsimp only
    rw [← simpleScalar_spec k, ofCharacter_app]
  map_mul' s t := by
    apply MonoidHom.ext
    intro g
    obtain ⟨i, rfl⟩ := semisimpleUniversalGrading_faithful k ss g
    rw [MonoidHom.mul_apply, character_degree, character_degree, character_degree]
    apply Units.ext
    apply smul_left_injective k (id_nonzero i.rep)
    dsimp only
    rw [← simpleScalar_spec k, mul_app, s.simpleScalar_spec k, t.simpleScalar_spec k,
      Linear.smul_comp, Category.id_comp, smul_smul, Units.val_mul]

/-- Evaluation on each simple specifies the isomorphism without any basis choices. -/
theorem characterEquiv_spec (s : TensorIdentityAut C) (i : SimpleClass C) :
    s.app i.rep = (characterEquiv k ss s ((d).degree i) : k) • 𝟙 i.rep := by
  change s.app i.rep = (s.character k ss ((d).degree i) : k) • 𝟙 i.rep
  rw [character_degree, s.simpleScalar_spec k i]

end CatLib.TensorIdentityAut
