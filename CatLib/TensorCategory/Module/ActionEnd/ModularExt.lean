/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:32:02 +08:00
-/
module

public import CatLib.Modular.GradedProjective
public import CatLib.FusionCategory.Center.Trace
public import CatLib.TensorCategory.Module.ActionEnd.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! # The modular relations on Ext from a twist -/

@[expose] public section
noncomputable section
namespace CatLib.GradedModular
open CategoryTheory Abelian MonoidalCategory ActionEnd
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe w

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [HasExt.{w} C] {X A : C}

/-- A natural endomorphism of the identity acts on either argument of
Ext in the same way, by naturality for exact functors. -/
theorem slide {D : Type*} [Category* D] [Abelian D] [HasExt.{w} D]
    {X Y : D} {n} (x : Ext.{w} X Y n) (t : 𝟭 D ⟶ 𝟭 D) :
    x.comp (Ext.mk₀ (t.app Y)) (add_zero n) =
      (Ext.mk₀ (t.app X)).comp x (zero_add n) := by
  simpa only [Ext.id_mapExactFunctor] using x.mapExactFunctor_comp_mk₀_natTransApp t

variable {W : ℕ → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (e : ∀ i, W i ≃ₗ[k] Ext.{w} X A i)
    (s t : A ≅ A)

def onDegree (n : ℕ) : W n ≃ₗ[k] W n :=
  (e n).trans ((extTarget k s n).trans (e n).symm)

theorem onDegree_apply (n : ℕ) (x : W n) :
    e n (onDegree e s n x) = (e n x).comp (Ext.mk₀ s.hom) (add_zero n) :=
  (e n).apply_symm_apply _

theorem fourth (θ : 𝟭 C ⟶ 𝟭 C) (u : θ.app X = 𝟙 X)
    (h : s.hom ≫ s.hom ≫ s.hom ≫ s.hom = θ.app A) (n : ℕ) (x : W n) :
    onDegree e s n (onDegree e s n (onDegree e s n (onDegree e s n x))) = x := by
  apply (e n).injective
  simp only [onDegree_apply,Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,
    Category.assoc,h,slide,u]
  exact Ext.mk₀_id_comp _

theorem third (c : kˣ)
    (h : t.hom ≫ s.hom ≫ t.hom ≫ s.hom ≫ t.hom ≫ s.hom = (c : k) • (s.hom ≫ s.hom))
    (n : ℕ) (x : W n) :
    onDegree e s n (onDegree e t n (onDegree e s n
      (onDegree e t n (onDegree e s n (onDegree e t n x))))) =
        (c : k) • onDegree e s n (onDegree e s n x) := by
  apply (e n).injective
  simp only [map_smul,onDegree_apply,Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,
    Category.assoc,h,Ext.mk₀_smul,Ext.comp_smul]

variable [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- Lyubashenko's two relations (7.6) on the adjoint object.
Products in the paper are written in right-to-left order. -/
structure Relations (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    (r : RibbonStructure C) {A : C} (s t : A ≅ A) : Prop where
  cube : ∃ c : kˣ, t.hom ≫ s.hom ≫ t.hom ≫ s.hom ≫ t.hom ≫ s.hom =
    (c : k) • (s.hom ≫ s.hom)
  fourth : s.hom ≫ s.hom ≫ s.hom ≫ s.hom = r.θ.inv.app A

theorem from_relations (r : RibbonStructure C) (h : Relations k r s t)
    (e : ∀ i, W i ≃ₗ[k] Ext.{w} (𝟙_ C) A i) :
    ∃! ρ : SL(2,ℤ) →* PGL k (⨁ i, W i),
      ρ S = project k _ (total (onDegree e s)) ∧
      ρ T = project k _ (total (onDegree e t)) := by
  have u : r.θ.inv.app (𝟙_ C) = 𝟙 _ := by
    simpa [FusionCenter.twist_tensorUnit r.toBraidingTwist] using r.θ.inv_hom_id_app (𝟙_ C)
  obtain ⟨c,hc⟩ := h.cube
  exact existsUnique _ _ c (fourth e s _ u h.fourth) (third e s t c hc)

end CatLib.GradedModular
