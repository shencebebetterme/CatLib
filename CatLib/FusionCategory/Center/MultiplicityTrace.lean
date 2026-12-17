/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:51:13 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.FusionCategory.Center.Trace
public import Mathlib.LinearAlgebra.Trace

/-! # Ribbon traces on multiplicity spaces -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]
  (r : RibbonStructure C)

private def blockTrace (X : C) (i : SimpleClass C) : (X ⟶ X) →ₗ[k] k :=
  (LinearMap.trace k (i.rep ⟶ X)).comp (Linear.comp (S := k) i.rep X X).flip

omit [IsAlgClosed k] [BraidedCategory C] [Fintype (SimpleClass C)] in
private theorem blockTrace_cyclic (i : SimpleClass C) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    blockTrace k X i (f ≫ g) = blockTrace k Y i (g ≫ f) := by
  have comp {A B D : C} (a : A ⟶ B) (b : B ⟶ D) : Linear.rightComp k i.rep (a ≫ b) =
      (Linear.rightComp k i.rep b).comp (Linear.rightComp k i.rep a) :=
    LinearMap.ext fun x => (Category.assoc x a b).symm
  change LinearMap.trace k _ (Linear.rightComp k i.rep _) = LinearMap.trace k _ (Linear.rightComp k i.rep _)
  rw [comp,comp,LinearMap.trace_comp_comm']

private theorem simple_block_trace (b : SimpleClass C) (f : b.rep ⟶ b.rep) :
    ribbonTrace k r b.rep f = ∑ i : SimpleClass C,
      ribbonTrace k r i.rep (𝟙 _) * blockTrace k b.rep i f := by
  obtain ⟨z,hz⟩ := endomorphism_simple_eq_smul_id k f
  have id (i : SimpleClass C) : blockTrace k b.rep i (𝟙 _) = if i=b then 1 else 0 := by
    change LinearMap.trace k _ (Linear.rightComp k i.rep (𝟙 _)) = _
    have e : Linear.rightComp k i.rep (𝟙 b.rep) = LinearMap.id := LinearMap.ext fun _ => Category.comp_id _
    rw [e,LinearMap.trace_id,finrank_hom_simple_simple k,← SimpleClass.of_eq_iff,SimpleClass.of_rep,SimpleClass.of_rep]
    split <;> simp
  rw [←hz,map_smul,smul_eq_mul]
  simp only [map_smul,smul_eq_mul,id,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact mul_comm _ _

/-- The categorical trace of an arbitrary endomorphism is the sum of its
ordinary traces on the simple multiplicity spaces, weighted by the respective
ribbon dimensions. -/
theorem ribbonTrace_eq_sum_multiplicity_trace (X : C) (f : X ⟶ X) :
    ribbonTrace k r X f = ∑ i : SimpleClass C, ribbonTrace k r i.rep (𝟙 _) *
      LinearMap.trace k (i.rep ⟶ X) (Linear.rightComp k i.rep f) := by
  change _ = ∑ i : SimpleClass C, _ * blockTrace k X i f
  obtain ⟨n,B,⟨e⟩⟩ := exists_rep_decomposition k X
  let inc (j : Fin n) := biproduct.ι (fun j => (B j).rep) j ≫ e.inv
  let pr (j : Fin n) := e.hom ≫ biproduct.π (fun j => (B j).rep) j
  have total : ∑ j, pr j ≫ inc j = 𝟙 X := by
    simp only [pr,inc,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π _ _)]
    rw [← Preadditive.sum_comp,biproduct.total]
    simp
  have expand : f = ∑ j, pr j ≫ (inc j ≫ f) := by
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp,total,Category.id_comp]
  rw [expand,map_sum]
  simp_rw [map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have cyc := congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    (r.trace_cyclic (pr j) (inc j ≫ f))
  change ribbonTrace k r X _ = ribbonTrace k r (B j).rep _ at cyc
  rw [cyc,simple_block_trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [blockTrace_cyclic k i (pr j)]

end CatLib.FusionCenter
