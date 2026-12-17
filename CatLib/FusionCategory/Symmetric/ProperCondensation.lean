/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:20:05 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.Detection
public import CatLib.FusionCategory.Symmetric.OperatorRepresentation
public import CatLib.FusionCategory.Symmetric.UniversalAlgebra
public import CatLib.FusionCategory.Symmetric.PositiveSymmetry

/-!
# Proper condensation in a positive symmetric fusion category

The finite-stage operator construction detects any prescribed nonzero
parameter `X` in a connected étale algebra. For a nonunit simple this is
a proper condensation. This supplies the induction step in the proof of
Deligne's theorem. Compare Etingof et al., *Tensor Categories*, §9.9.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Tannaka FusionCenter
set_option backward.isDefEq.respectTransparency false

section Even
variable {k : Type*} [Field k] [NeZero (2 : k)] {C : Type*} [Category* C]
    [FusionCategory k C] [SymmetricCategory C]

/-- An ordinary symmetric fiber functor is a super fiber functor concentrated in degree zero. -/
theorem IsFiberFunctor.even {F : C ⥤ ModuleCat k} [F.Braided] (h : IsFiberFunctor k F) :
    IsSuperFiberFunctor F 1 := by
  refine ⟨h, one_mul _, fun X Y => ?_⟩
  change _ = (Parity.sign k (𝟙 (F.obj X)) (𝟙 (F.obj Y)) ≫
    (β_ (F.obj X) (F.obj Y)).hom) ≫ Functor.LaxMonoidal.μ F Y X
  rw [Parity.sign, tensorHom_id, tensorHom_id, ← MonoidalPreadditive.add_whiskerRight,
    Parity.even_add_odd, id_whiskerRight, Category.id_comp]
  exact Functor.LaxBraided.braided (F := F) X Y

/-- A symmetric fiber functor sends the canonical symmetric trace to ordinary dimension. -/
theorem IsFiberFunctor.symmetricDimension_eq_finrank {F : C ⥤ ModuleCat k} [F.Braided]
    (h : IsFiberFunctor k F) (X : C) :
    symmetricDimension k X = Module.finrank k (F.obj X) := by
  let := h.finite X
  refine h.even.pivotalDimension_eq_trace X |>.trans ?_
  exact LinearMap.trace_id k (F.obj X)

end Even

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]

/-- Tannakian categories have `dim X = FPdim X` in their given symmetry. -/
theorem IsTannakian.positive (h : IsTannakian ℂ C) : IsPositiveSymmetric C := by
  obtain ⟨F,_,hF⟩ := h
  let := hF.preservesFiniteLimits
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  intro i
  rw [hF.symmetricDimension_eq_finrank, fusionFPDim_eq_finrank_of_tensorFunctor F hF.finite,
    Complex.ofReal_natCast]

section
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]

/-- Every nonzero object of a positive symmetric fusion category admits
a nonzero map to a connected étale algebra. For `X` simple the map is monic. -/
theorem IsPositiveSymmetricOver.exists_connected_etale (pos : IsPositiveSymmetricOver k C)
    (X : C) (hx : ¬ Limits.IsZero X) :
    ∃ (A : C) (_ : MonObj A), IsConnectedEtaleAlgebraObject k A ∧ ∃ f : X ⟶ A, f ≠ 0 := by
  obtain ⟨W,S,χ,a,ha,ne⟩ := pos.exists_detecting_character X hx
  obtain ⟨A,u,h⟩ := χ.exists_universal_over pos
  refine ⟨A,h.algebra,h.connected_etale_over pos,h.classify a ha,fun z => ne ?_⟩
  have e := h.classify_spec a ha
  rwa [z, OperatorFamily.pre_zero] at e

/-- A positive symmetric category with a nonunit simple is not completely anisotropic. -/
theorem IsPositiveSymmetricOver.not_anisotropic (pos : IsPositiveSymmetricOver k C)
    (h : ∃ i : SimpleClass C, i ≠ fusionUnitClass k) : ¬ IsCompletelyAnisotropic k C := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨A,_,et,f,hf⟩ := pos.exists_connected_etale i.rep (Simple.not_isZero _)
  exact et.not_anisotropic i hi f hf

end

theorem IsPositiveSymmetric.exists_connected_etale (pos : IsPositiveSymmetric C)
    (X : C) (hx : ¬ Limits.IsZero X) :
    ∃ (A : C) (_ : MonObj A), IsConnectedEtaleAlgebraObject ℂ A ∧ ∃ f : X ⟶ A, f ≠ 0 :=
  pos.toOver.exists_connected_etale X hx

theorem IsPositiveSymmetric.not_anisotropic (pos : IsPositiveSymmetric C)
    (h : ∃ i : SimpleClass C, i ≠ fusionUnitClass ℂ) : ¬ IsCompletelyAnisotropic ℂ C :=
  pos.toOver.not_anisotropic h

end CatLib
