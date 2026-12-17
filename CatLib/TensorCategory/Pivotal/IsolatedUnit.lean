/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:59:15 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SeparatedExtensions
public import CatLib.TensorCategory.Pivotal.SemisimpleTraces
public import CatLib.TensorCategory.ChevalleyCriterion

/-! # Local nonvanishing of categorical dimensions

For a simple object it is enough that the tensor unit have no extensions
by the composition factors of its product with its right dual. This makes
the pivotal evaluation split and the coevaluation line pairs nontrivially.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]

theorem HasFiniteLength.ext_one_of_subquotients [HasExt.{w} C] {Y : C}
    (hy : HasFiniteLength Y) (X : C)
    (hs : ∀ (S : C) [Simple S], IsSubquotientOf S Y → Subsingleton (Ext.{w} X S 1)) :
    Subsingleton (Ext.{w} X Y 1) := by
  obtain ⟨s⟩ := hy
  induction s with
  | zero z =>
    refine subsingleton_of_forall_eq 0 fun e => ?_
    rw [← Ext.comp_mk₀_id e, z.eq_zero_of_src (𝟙 _), Ext.mk₀_zero, Ext.comp_zero]
  | snoc S ex simple _ ih =>
    have := hs S.X₃ ⟨_, 𝟙 _, S.g, inferInstance, ex.epi_g⟩
    have := ih (fun A _ e => hs A (e.trans ⟨_,S.f,𝟙 _,ex.mono_f,inferInstance⟩))
    refine subsingleton_of_forall_eq 0 fun e => ?_
    obtain ⟨a,rfl⟩ := Ext.covariant_sequence_exact₂ X ex e (Subsingleton.elim _ _)
    rw [Subsingleton.elim a 0, Ext.zero_comp]

theorem splitEpi_of_subquotients [HasExt.{w} C] {X Y : C} (p : Y ⟶ X) [Epi p]
    (hy : HasFiniteLength (kernel p))
    (hs : ∀ (S : C) [Simple S], IsSubquotientOf S Y → Subsingleton (Ext.{w} X S 1)) :
    IsSplitEpi p := by
  have hv : Subsingleton (Ext.{w} X (kernel p) 1) := hy.ext_one_of_subquotients X (fun S _ h =>
    hs S (h.trans ⟨_,kernel.ι p,𝟙 _,inferInstance,inferInstance⟩))
  have he : (ShortComplex.kernelSequence p).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p)
      (inferInstanceAs (Mono (kernel.ι p))) (inferInstanceAs (Epi p))
  have hz : he.extClass = 0 := @Subsingleton.elim (Ext.{w} X (kernel p) 1) hv _ _
  obtain ⟨sp⟩ := splitting_of_extClass_eq_zero he hz
  exact sp.isSplitEpi_g

variable (k : Type*) [Field k] [IsAlgClosed k] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsTensorCategory k C]

include k in
theorem leftQuantumTrace_ne_zero_of_isolated_unit [HasExt.{w} C] {X : C} [Simple X]
    (a : X ≅ (doubleDual C).obj X)
    (hs : ∀ (S : C) [Simple S], IsSubquotientOf S (X ⊗ (Xᘁ : C)) →
      Subsingleton (Ext.{w} (𝟙_ C) S 1)) : leftQuantumTrace a.hom ≠ 0 := by
  let : Simple (𝟙_ C) := RingCategory.simpleUnit (C := C) k
  let : Simple (Xᘁ) := simple_rightDual_of_simple k X
  let p := a.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ)
  have he : Epi (ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ)) :=
    (coevaluation_mono_evaluation_epi (Xᘁ : C) ((Xᘁ : C)ᘁ) (id_nonzero _)).2
  have : Epi p := epi_comp' (f := (whiskerRightIso a (Xᘁ : C)).hom) inferInstance he
  have := splitEpi_of_subquotients p (LocallyFinite.finite_length k (kernel p)) hs
  let E := (Linear.homCongr k (λ_ X).symm (Iso.refl X)) ≪≫ₗ tensorRightHomLinearEquiv k _ X (Xᘁ) X
  have hd := E.finrank_eq.symm.trans (finrank_endomorphism_simple_eq_one k X)
  have hi := (exactPairing_maps_ne_zero X (Xᘁ) (id_nonzero X)).1
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hi).mp hd (section_ p)
  intro h
  have hz : η_ X (Xᘁ : C) ≫ p = 0 := congrArg End.asHom h
  apply id_nonzero (𝟙_ C)
  rw [← IsSplitEpi.id p, ← hc, Linear.smul_comp, hz, smul_zero]

end CatLib
