/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:42:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockTraceWeight
import all CatLib.FusionCategory.Dimension.BlockGram

/-! # The intrinsic simple-object sum of a rectangular block -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits BlockMorita
open scoped Classical MonoidalLeftAction CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
local notation "B" => Block u u
local notation "M" => Block u v
local notation "P" => block u v

open FusionCenter

/-- Match a block's own simple classes to supported simple classes
of the ambient category. -/
def labelsEquiv : SimpleClass M ≃ Labels u v := by
  let (i : SimpleClass M) := simple_underlying u v i.rep
  let f (i : SimpleClass M) : Labels u v := ⟨SimpleClass.of i.rep.obj,
    block_of_retract u v (Retract.ofIso (SimpleClass.repOfIso i.rep.obj)) i.rep.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j eq
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp (congrArg Subtype.val eq :
      SimpleClass.of i.rep.obj = SimpleClass.of j.rep.obj)
    simpa using SimpleClass.of_eq_iff.mpr ⟨(P).isoMk (X := i.rep) (Y := j.rep) e⟩
  · rintro ⟨i,hi⟩
    let J : M := ⟨i.rep,hi⟩
    let : Simple J.obj := inferInstanceAs (Simple i.rep)
    let := simple u v J
    refine ⟨SimpleClass.of J,Subtype.ext ?_⟩
    have e : (SimpleClass.of J).rep.obj ≅ i.rep := (P).ι.mapIso (SimpleClass.repOfIso J)
    exact (SimpleClass.of_eq_iff.mpr ⟨e⟩).trans (SimpleClass.of_rep i)

def labelsEquiv_rep (i : SimpleClass M) : (labelsEquiv u v i).val.rep ≅ i.rep.obj := by
  let := simple_underlying u v i.rep
  exact SimpleClass.repOfIso i.rep.obj

variable [Simple U] [Simple V]

private theorem transport_trace {J K : A} (e : J ≅ K) (s : K ⟶ (doubleDual A).obj K) :
    leftQuantumTrace (e.hom ≫ s ≫ (doubleDual A).map e.inv) = leftQuantumTrace s := by
  rw [leftQuantumTrace_cyclic, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    (doubleDual A).map_id, Category.comp_id]

theorem norm_iso {J K : A} [Simple J] (e : J ≅ K) (s : J ≅ (doubleDual A).obj J)
    (t : K ≅ (doubleDual A).obj K) :
    blockNormOfIso ℂ u v s = blockNormOfIso ℂ u v t := by
  let : Simple K := Simple.of_iso e.symm
  let b := e ≪≫ t ≪≫ (doubleDual A).mapIso e.symm
  rw [blockNormOfIso_independent ℂ u v s b, norm_product, norm_product]
  have h : leftQuantumTrace b.hom = leftQuantumTrace t.hom := transport_trace e t.hom
  have hd : leftQuantumTrace (rightAdjointMate b.inv) = leftQuantumTrace (rightAdjointMate t.inv) := by
    simp only [b, Iso.trans_inv, comp_rightAdjointMate, Category.assoc]
    exact transport_trace (dualIso e).symm (rightAdjointMate t.inv)
  rw [h, hd]

theorem norm_dual {J : A} [Simple J] (s : J ≅ (doubleDual A).obj J) :
    blockNormOfIso ℂ v u (dualIso s).symm = blockNormOfIso ℂ u v s := by
  let := simple_rightDual ℂ J
  rw [norm_product, norm_product, mul_comm]
  have eq : leftQuantumTrace ((doubleDual A).map s.hom) = leftQuantumTrace s.hom := by
    simpa using (leftQuantumTrace_cyclic s.hom (𝟙 _)).symm
  exact congrArg (· * unitComponent ℂ v (leftQuantumTrace (rightAdjointMate s.inv)))
    (congrArg (unitComponent ℂ u) eq)

/-- The ambient sum can be taken over the actual simple objects of the block,
with any objectwise choices of double-dual comparisons. -/
theorem dimension_sum [Fintype (SimpleClass M)]
    (s : ∀ i : SimpleClass M, i.rep.obj ≅ (doubleDual A).obj i.rep.obj) :
    blockDimension ℂ u v = ∑ i, blockNormOfIso ℂ u v (s i) := by
  let := SimpleClass.fintype ℂ A
  unfold blockDimension
  rw [← Finset.sum_filter, Finset.sum_subtype _ (by simp : ∀ i : SimpleClass A,
      i ∈ Finset.univ.filter (fun i => block u v i.rep) ↔ block u v i.rep)]
  exact Fintype.sum_equiv (labelsEquiv u v) _ _ (fun i =>
    (norm_iso u v (labelsEquiv_rep u v i) _ (s i)).symm) |>.symm

theorem dimension_opposite : blockDimension ℂ u v = blockDimension ℂ v u := by
  let := finite u v
  let := finite v u
  let := SimpleClass.fintype ℂ M
  let := SimpleClass.fintype ℂ (Block v u)
  let s (J : A) := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) J).some
  rw [dimension_sum u v (fun i => s i.rep.obj), dimension_sum v u (fun i => s i.rep.obj)]
  refine Fintype.sum_equiv (oppositeEquiv u v) _ _ ?_
  intro i
  let := simple_underlying v u (oppositeEquiv u v i).rep
  let := simple_underlying u v i.rep
  have e : (oppositeEquiv u v i).rep.obj ≅ (i.rep.objᘁ : A) := (block v u).ι.mapIso (oppositeEquiv_rep u v i)
  exact (norm_dual u v (s i.rep.obj)).symm.trans
    (norm_iso v u e (s (oppositeEquiv u v i).rep.obj) (dualIso (s i.rep.obj)).symm).symm

end CatLib.Frobenius.LocalBlock
