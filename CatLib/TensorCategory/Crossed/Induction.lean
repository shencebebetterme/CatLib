/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:26:03 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Regular
public import CatLib.TensorCategory.Crossed.Dimension

/-! # Testing gauged centralization by Frobenius reciprocity

An equivariant morphism out of `Ind X ⊗ Y` is determined by the summand
`X ⊗ Y.obj`. Thus for neutral `X` and `Y.obj` the monodromy of `Ind X` and
`Y` is trivial iff the neutral monodromy of `X` and `Y.obj` is trivial.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
namespace CatLib

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [CategoricalGroupAction G C] [TensorGroupAction k G C]

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
/-- Forgetting equivariance commutes with currying against the right dual. -/
theorem EquivariantObject.tensorRightHomEquiv_hom {X Y Z : EquivariantObject G C}
    (f : X ⊗ Y ⟶ Z) :
    (tensorRightHomEquiv X Y (Yᘁ) Z f).hom =
      tensorRightHomEquiv X.obj Y.obj (Y.objᘁ) Z.obj f.hom := by
  change (ρ_ X.obj).inv ≫ (𝟙 X.obj ⊗ₘ η_ Y.obj (Y.objᘁ)) ≫
    (α_ X.obj Y.obj (Y.objᘁ)).inv ≫ (f.hom ⊗ₘ 𝟙 (Y.objᘁ)) = _
  rw [id_tensorHom, tensorHom_id]
  rfl

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
/-- Frobenius reciprocity after currying the factor `Y`. Restricting to
`X ⊗ Y.obj` detects equality of maps out of `Ind X ⊗ Y`. -/
theorem EquivariantObject.induction_tensor_ext [Finite G] {X : C} {Y Z : EquivariantObject G C}
    {f g : (induction G C).obj X ⊗ Y ⟶ Z}
    (h : inductionι G X ▷ Y.obj ≫ f.hom = inductionι G X ▷ Y.obj ≫ g.hom) : f = g := by
  apply (tensorRightHomEquiv _ Y (Yᘁ) Z).injective
  apply (inductionHomEquiv X _).injective
  change inductionι G X ≫ (tensorRightHomEquiv _ Y (Yᘁ) Z f).hom =
    inductionι G X ≫ (tensorRightHomEquiv _ Y (Yᘁ) Z g).hom
  rw [tensorRightHomEquiv_hom, tensorRightHomEquiv_hom]
  apply (tensorRightHomEquiv X Y.obj (Y.objᘁ) Z.obj).symm.injective
  rw [tensorRightHomEquiv_symm_naturality, tensorRightHomEquiv_symm_naturality,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, h]

namespace CrossedBraiding
open EquivariantObject CategoricalGroupAction

variable {γ : FusionGrading k C G} (B : CrossedBraiding γ)

include B in
/-- Conjugation fixes degree `1`, so every translate of a neutral object is neutral. -/
theorem translate_neutral (g : G) {X : C} (h : γ.component k C 1 X) :
    γ.component k C 1 ((act C g).obj X) := by
  simpa using B.translate g h

variable [Finite G]

include B in
/-- Induction of a neutral object has neutral carrier. -/
theorem induction_neutral {X : C} (h : γ.component k C 1 X) :
    γ.component k C 1 ((induction G C).obj X).obj :=
  γ.neutralClasses.induction_mem fun g => B.translate_neutral g h

/-- For `X ∈ C₁` and `Y ∈ (C₁)ᴳ`, centralization of `Ind X` against `Y`
is detected before equivariantization on `X` against `Y.obj`. -/
theorem induction_centralizes_iff (X : γ.Component 1) (Y : EquivariantObject G C)
    (hy : γ.component k C 1 Y.obj) :
    letI := B.gauging
    letI := B.neutralBraided
    Centralizes ((induction G C).obj X.obj) Y ↔
      Centralizes X (⟨Y.obj,hy⟩ : γ.Component 1) := by
  let := B.gauging
  let := B.neutralBraided
  let I := (induction G C).obj X.obj
  let j := inductionι G X.obj
  let p := inductionπ G X.obj
  let M := (B.neutralIso X.property Y.obj).hom ≫ (B.neutralIso hy X.obj).hom
  have res : j ▷ Y.obj ≫ (B.exchange I.obj Y).hom ≫ (B.exchange Y.obj I).hom =
      M ≫ j ▷ Y.obj := by
    rw [B.exchange_left_assoc, B.exchange_neutral X.property, B.exchange_neutral hy,
      B.neutralIso_right, ← Category.assoc]
  constructor
  · intro h
    rw [(B.centralizes_iff I Y).mp h, Category.comp_id] at res
    have q := congrArg (· ≫ p ▷ Y.obj) res
    rw [Category.assoc, ← comp_whiskerRight, inductionι_π, id_whiskerRight, Category.comp_id] at q
    exact ObjectProperty.hom_ext _ q.symm
  · intro h
    have hM : M = 𝟙 _ := congrArg (fun f => f.hom) h
    apply EquivariantObject.induction_tensor_ext
    change j ▷ Y.obj ≫ (B.exchange I.obj Y).hom ≫ (B.exchange Y.obj I).hom = j ▷ Y.obj ≫ 𝟙 _
    rw [res, hM, Category.id_comp, Category.comp_id]

end CrossedBraiding
end CatLib
