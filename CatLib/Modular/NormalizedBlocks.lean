/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:11:39 +08:00
-/
module

public import CatLib.Modular.NormalizedTrace
public import CatLib.CategoryTheory.Semisimple.CyclicTrace

/-! # Mixed-trace contributions of multiplicity spaces -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedFusionTrace
open CategoryTheory Limits MonoidalCategory CatLib.FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  (ψ : 𝟭 C ≅ doubleDual C)

private def weightedBlocks [Fintype (SimpleClass C)] (X : C) : (X ⟶ X) →ₗ[k] k :=
  ∑ i : SimpleClass C, rightDim k ψ i.rep •
    (LinearMap.trace k (i.rep ⟶ X)).comp (Linear.comp (S := k) i.rep X X).flip

/-- Every positive trace is the sum of the ordinary traces on multiplicity
spaces, weighted by the positive dimensions of the simple objects. -/
theorem positiveTrace_blocks [Fintype (SimpleClass C)] (X : C) (a : X ⟶ X) :
    positiveTrace k ψ a = ∑ i : SimpleClass C, rightDim k ψ i.rep *
      LinearMap.trace k (i.rep ⟶ X) (Linear.rightComp k i.rep a) := by
  let q (U : C) := (quantumDimensionLinear k U).comp (Linear.rightComp k U (ψ.hom.app U))
  change q X a = _
  have eval (U : C) (t : U ⟶ U) : weightedBlocks k ψ U t = ∑ i : SimpleClass C,
      rightDim k ψ i.rep * LinearMap.trace k _ (Linear.rightComp k i.rep t) := by
    simp [weightedBlocks, Linear.rightComp]
    rfl
  rw [← eval]
  apply (IsMultifusionCategory.semisimple (k := k) X).cyclic_trace_ext q (weightedBlocks k ψ)
  · intro U V f g
    change quantumDimension k ((f ≫ g) ≫ ψ.hom.app U) = quantumDimension k ((g ≫ f) ≫ ψ.hom.app V)
    unfold quantumDimension
    apply congrArg
    rw [Category.assoc, leftQuantumTrace_cyclic f, Category.assoc, ← ψ.hom.naturality f]
    simp only [Functor.id_map, Category.assoc]
  · intro U V f g
    rw [eval,eval]; apply Finset.sum_congr rfl; intro i _
    have comp {A B D : C} (a : A ⟶ B) (b : B ⟶ D) : Linear.rightComp k i.rep (a ≫ b) =
        (Linear.rightComp k i.rep b).comp (Linear.rightComp k i.rep a) :=
      LinearMap.ext fun x => (Category.assoc x a b).symm
    rw [comp,comp,LinearMap.trace_comp_comm']
  · intro U hU
    change positiveTrace k ψ (𝟙 U) = _
    rw [positiveTrace_id,eval]
    have dim (i : SimpleClass C) : LinearMap.trace k _ (Linear.rightComp k i.rep (𝟙 U)) =
        if i = SimpleClass.of U then 1 else 0 := by
      rw [show Linear.rightComp k i.rep (𝟙 U) = LinearMap.id from LinearMap.ext fun _ => Category.comp_id _,
        LinearMap.trace_id, finrank_hom_simple_simple k, ← SimpleClass.of_eq_iff, SimpleClass.of_rep]
      split <;> simp
    simp only [dim,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    let e := (SimpleClass.repOfIso U).symm
    exact quantumDimension_conjugate k e _ _ (ψ.hom.naturality e.hom)

end CatLib.BraidedFusionTrace
