/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:40:04 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Conjugacy.ClassSum
public import CatLib.FusionCategory.Center.InductionMarkovTraceAll
public import CatLib.FusionCategory.Center.FormalCodegreeFusion
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Traces of conjugacy class projections without a sphericality assumption -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.CharacterTable
open CategoryTheory MonoidalCategory Limits Category
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FusionCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
    (p : PivotalStructure C)
local notation "R" => k ⊗[ℤ] GrothendieckRing C
local notation "B" => (GrothendieckRing.compositionBasis (C := C) k).baseChange k
local notation "U" => I.obj (𝟙_ C)
variable [Fintype (SimpleClass C)]
local notation "A" => Sigma.fst (U)
local notation "D" => fusionDualClass (C := C) k
local notation "G" => categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep)
variable (n : categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep) ≠ 0)
variable (r : Conjugacy k I)
local notation "o" => fusionUnitClass (C := C) k

/-- Transfer through the unique comparison of right adjoints. -/
theorem compare_character (X : C) :
    let e := (a.rightAdjointUniq (inductionAdjunction k).2).app (𝟙_ C)
    (characterEnd k a p X).asHom ≫ e.hom = e.hom ≫ transferEnd k p X := by
  let b := (inductionAdjunction (C := C) k).2
  let e := (a.rightAdjointUniq b).app (𝟙_ C)
  have c : e.hom.f ≫ b.counit.app (𝟙_ C) = a.counit.app (𝟙_ C) :=
    Adjunction.homEquiv_symm_rightAdjointUniq_hom_app a b _
  have t := characterEnd_apply k a p X
  rw [classFunctionEquiv_apply] at t
  apply (b.homEquiv _ _).symm.injective
  change ((characterEnd k a p X).asHom.f ≫ e.hom.f) ≫ b.counit.app (𝟙_ C) =
    (e.hom.f ≫ (transferEnd k p X).f) ≫ b.counit.app (𝟙_ C)
  rw [assoc,c,t,assoc,transferEnd_counit,← transfer_precomp]
  exact congrArg (transfer p X (U)) c.symm

def trace (Z : Center C) : End Z →ₗ[k] k :=
  (pivotalScalarTrace k p Z.1).comp (((Center.forget C).mapLinearMap k).comp End.linearEquiv.toLinearMap)

theorem trace_basis (i : SimpleClass C) :
    trace k p (U) (equivalence k a p ((B) i)) = if i = (o) then (G) else 0 := by
  let e := (a.rightAdjointUniq (inductionAdjunction k).2).app (𝟙_ C)
  rw [equivalence_basis]
  have eq : (characterEnd k a p i.rep).asHom = (e.hom ≫ transferEnd k p i.rep) ≫ e.inv := by
    rw [← compare_character k a p i.rep,assoc,e.hom_inv_id,comp_id]
  change pivotalScalarTrace k p (A) (characterEnd k a p i.rep).asHom.f = _
  rw [eq,Center.comp_f,Center.comp_f,pivotalScalarTrace_cyclic,← assoc,← Center.comp_f,
    e.inv_hom_id,Center.id_f]
  erw [id_comp]
  split_ifs with h
  · subst i
    rw [transferEnd_unit_rep_over]
    change quantumDimension k (𝟙 _ ≫ p.iso.hom.app (inductionEnd (𝟙_ C))) = _
    rw [id_comp,categoricalDimOfIso_eq_pivotal_sum k p]
    change pivotalDimension k p (inductionEnd (𝟙_ C)) = _
    unfold inductionEnd
    rw [pivotalDimension_biproduct]
    simp only [pivotalDimension_tensor,pivotalDimension_unit_over,mul_one]
  · exact transferEnd_trace_nonunit k p i h

theorem trace_eq (x : R) :
    trace k p (U) (equivalence k a p x) = (B).repr x (o) * (G) := by
  conv_lhs => rw [← (B).sum_repr x]
  simp only [map_sum,map_smul,trace_basis,smul_eq_mul,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

omit [Fintype (SimpleClass C)] in
theorem trace_block : trace k p (U) (block k p n r) = size k p r := by
  change pivotalScalarTrace k p (A) ((retraction k p n r).f ≫ (inclusion k r).f) = _
  rw [pivotalScalarTrace_cyclic,← Center.comp_f,split,Center.id_f]
  change quantumDimension k (𝟙 _ ≫ p.iso.hom.app _) = _
  rw [id_comp]
  rfl

theorem coeff_unit : (B).repr (component k a p n r) (o) * (G) = size k p r := by
  rw [← trace_eq k a p,component,AlgEquiv.apply_symm_apply,trace_block]

end CatLib.FusionCenter.CharacterTable
