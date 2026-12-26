/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Modular.SMatrix
public import CatLib.TensorCategory.Split.Semisimple
public import Mathlib.LinearAlgebra.Trace

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # Traces on Hom spaces and the categorical trace -/

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCategory

universe w v u

namespace IsSplittingFamily

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasScalarEnd k (𝟙_ C)]
  [RightRigidCategory C] [PivotalStructure C] [∀ X Y : C, Module.Finite k (X ⟶ Y)]
  {ι : Type w} [Fintype ι] {s : ι → C}

omit [Fintype ι] [RightRigidCategory C] [PivotalStructure C] [MonoidalCategory C]
  [∀ X Y : C, Module.Finite k (X ⟶ Y)] in
lemma trace_rightComp_eq_zero (h : IsSplittingFamily k s) {i j : ι} (hij : i ≠ j)
    (m : s j ⟶ s j) : LinearMap.trace k (s i ⟶ s j) (Linear.rightComp k (s i) m) = 0 := by
  have : Linear.rightComp k (s i) m = 0 :=
    LinearMap.ext fun f => by simp [h.eq_zero i j hij f]
  rw [this, map_zero]

/-- The trace of composition with an endomorphism on the Hom spaces out of the family, weighted
by the dimensions, is the categorical trace. -/
theorem sum_qdim_mul_trace_rightComp (h : IsSplittingFamily k s) {U : C} (g : U ⟶ U) :
    ∑ i, qdim k (s i) * LinearMap.trace k (s i ⟶ U) (Linear.rightComp k (s i) g) =
      endScalar k (ChosenPivotal.leftTrace g) := by
  obtain ⟨n, idx, u, v, huv⟩ := h.exists_sum_eq_id U
  have hg : ∀ i, Linear.rightComp k (s i) g =
      ∑ a, Linear.rightComp k (s i) (v a ≫ g) ∘ₗ Linear.rightComp k (s i) (u a) := fun i =>
    LinearMap.ext fun f => by
      calc f ≫ g = f ≫ (∑ a, u a ≫ v a) ≫ g := by rw [huv, Category.id_comp]
        _ = _ := by simp [Preadditive.comp_sum, Preadditive.sum_comp, LinearMap.sum_apply]
  have hcat : ChosenPivotal.leftTrace g = ∑ a, ChosenPivotal.leftTrace (v a ≫ g ≫ u a) := by
    calc ChosenPivotal.leftTrace g = ChosenPivotal.leftTrace (∑ a, (g ≫ u a) ≫ v a) := by
          simp only [Category.assoc, ← Preadditive.comp_sum, huv, Category.comp_id]
      _ = ∑ a, ChosenPivotal.leftTrace ((g ≫ u a) ≫ v a) := catTrace_sum _ _
      _ = _ := Finset.sum_congr rfl fun a _ => ChosenPivotal.leftTrace_comp_comm _ _
  rw [hcat, endScalar_sum]
  simp only [hg, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcomm : ∀ i, LinearMap.trace k (s i ⟶ U)
      (Linear.rightComp k (s i) (v a ≫ g) ∘ₗ Linear.rightComp k (s i) (u a)) =
        LinearMap.trace k (s i ⟶ s (idx a)) (Linear.rightComp k (s i) (v a ≫ g ≫ u a)) :=
    fun i => by
    rw [LinearMap.trace_comp_comm']
    congr 1
    exact LinearMap.ext fun f => by simp
  simp only [hcomm]
  rw [Finset.sum_eq_single (idx a) (fun i _ hi => by rw [h.trace_rightComp_eq_zero hi, mul_zero])
    (fun hi => absurd (Finset.mem_univ _) hi)]
  obtain ⟨c, hc⟩ := h.exists_smul (idx a) (v a ≫ g ≫ u a)
  have hlin : Linear.rightComp k (s (idx a)) (c • 𝟙 (s (idx a))) = c • LinearMap.id :=
    LinearMap.ext fun f => by simp
  rw [hc, hlin, map_smul, LinearMap.trace_id, h.finrank_end_eq_one, catTrace_eq_smul_qdim,
    smul_eq_mul, Nat.cast_one, mul_one, mul_comm]

end IsSplittingFamily

end CatLib.FusionCategory
