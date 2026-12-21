/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:46:29 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Dimension
public import CatLib.Modular.SelfCrossing

/-! # Zesting preserves the trace on each homogeneous block -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {B : SuperWitt.Model ℂ} {X : Witt.Model ℂ} (i : LinearBraidedEmbedding ℂ B.C X.C)
variable (h : SuperWitt.IsMinimalExtension B X i)
local notation "H" => isFermion i
local notation "F" => includePiece (H) X.nd
local notation "L" => labels (H) X.nd
variable {r : RibbonStructure X.C} {s : RibbonStructure (model i).C}
variable (pr : PositiveRibbon r) (ps : PositiveRibbon s)
include h pr ps

theorem trace (A : Piece (isFermion i)) (g : A ⟶ A) :
    ribbonTrace ℂ s ((F).obj A) ((F).map g) = ribbonTrace ℂ r A.obj (Piece.hom g) := by
  let := SimpleClass.fintype ℂ X.C
  let := SimpleClass.fintype ℂ (model i).C
  rw [ribbonTrace_eq_sum_multiplicity_trace,ribbonTrace_eq_sum_multiplicity_trace]
  symm
  apply Fintype.sum_equiv (L)
  intro j
  rw [pr.dimension,ps.dimension,fp i h]
  congr 1
  let a : (label (H) j ⟶ A) ≃ₗ[ℂ] (j.rep ⟶ A.obj) :=
    LinearEquiv.ofBijective ((Piece.forget (H)).mapLinearMap ℂ)
      ((Piece.ff (H)).map_bijective _ _)
  let b : (label (H) j ⟶ A) ≃ₗ[ℂ] ((F).obj (label (H) j) ⟶ (F).obj A) :=
    LinearEquiv.ofBijective ((F).mapLinearMap ℂ) ((Functor.FullyFaithful.ofFullyFaithful (F)).map_bijective _ _)
  let e := a.symm.trans (b.trans (Linear.homCongr ℂ (repIso (H) X.nd j).symm (Iso.refl _)))
  rw [← LinearMap.trace_conj' _ e]
  congr 1
  apply LinearMap.ext
  intro u
  obtain ⟨u,rfl⟩ := e.surjective u
  obtain ⟨u,rfl⟩ := a.surjective u
  simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,e.symm_apply_apply]
  change e (a (u ≫ g)) = e (a u) ≫ (F).map g
  simp only [e,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  change ((repIso (H) X.nd j).hom ≫ (F).map (u ≫ g)) ≫ 𝟙 _ =
    (((repIso (H) X.nd j).hom ≫ (F).map u) ≫ 𝟙 _) ≫ (F).map g
  rw [Functor.map_comp,Category.comp_id,Category.comp_id,Category.assoc]

omit h ps in
theorem trace_line {Y : X.C} (g : Y ⟶ Y) :
    ribbonTrace ℂ r _ (fermion i ◁ g) = ribbonTrace ℂ r _ g := by
  let := (H).simple
  have t : ribbonTrace ℂ r _ (𝟙 (fermion i)) = 1 := by rw [pr.dimension,fpLine,Complex.ofReal_one]
  rw [← id_tensorHom,← one_mul (ribbonTrace ℂ r Y g),← t]
  let q := r.toBraidingTwist.toPivotal
  change quantumDimension ℂ ((𝟙 _ ⊗ₘ g) ≫ q.iso.hom.app (fermion i ⊗ Y)) = _
  rw [q.tensor, ← Category.assoc, tensorHom_comp_tensorHom]
  exact quantumDimension_tensor ℂ (𝟙 _ ≫ q.iso.hom.app (fermion i)) (g ≫ q.iso.hom.app Y)

end CatLib.Fermionic.Zest