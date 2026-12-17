/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:14:25 +08:00
-/
module

public import CatLib.Modular.NormalizedBlocks
public import CatLib.Modular.NormalizedLoops
public import CatLib.Modular.NormalizedPlanar
public import CatLib.TensorCategory.Pivotal.PairedTrace

/-! # The nonspherical Hopf-link product formula (EGNO 8.19.5) -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedFusionTrace
open CategoryTheory Limits MonoidalCategory CatLib.FusionCenter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (ψ : 𝟭 C ≅ doubleDual C)

omit [IsAlgClosed k] [BraidedCategory C] in
private theorem partialTraceLeft_smul {X Y D : C} (u : 𝟙_ C ⟶ D ⊗ X) (v : D ⊗ X ⟶ 𝟙_ C)
    (c : k) (f : X ⊗ Y ⟶ X ⊗ Y) :
    partialTraceLeft u v (c • f) = c • partialTraceLeft u v f := by
  simp [partialTraceLeft, monoidalComp, Linear.comp_smul, Linear.smul_comp]

/-- Closing the two positive strands using their tensor product comparison
gives the product of their simple Hopf-link scalars. -/
private theorem tensor_loop_trace (X Y Z : C) [Simple X] [Simple Y] [Simple Z] :
    let t := (ψ.app Y ⊗ᵢ ψ.app Z) ≪≫ doubleDualTensor Y Z
    quantumDimension k ((negativeLoop k ψ X).app (Y ⊗ Z) ≫ t.hom) =
      rightDim k ψ Z * normalizedS k ψ X Z *
        (leftDim k ψ X * normalizedS k ψ X Y * rightDim k ψ Y) := by
  intro t
  let m := (doubleBraiding X (Y ⊗ Z)).hom
  let L := negativeLoop k ψ X
  let a := η_ Z (Zᘁ)
  let b := bidualCap (ψ.app Z)
  have scaled : partialTraceRight a b (L.app (Y ⊗ Z)) =
      (rightDim k ψ Z * normalizedS k ψ X Z) • L.app Y := by
    change partialTraceRight a b (partialTraceLeft _ _ m) = _
    rw [partialTrace_middle, partialTraceRight_monodromy, positiveLoop_simple k ψ X Z]
    simp only [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, partialTraceLeft_smul]
    rfl
  have close : quantumDimension k (L.app (Y ⊗ Z) ≫ t.hom) =
      positiveTrace k ψ (partialTraceRight a b (L.app (Y ⊗ Z))) := by
    unfold quantumDimension positiveTrace
    apply congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    apply End.ext
    exact (tensorLeftClosure (ψ.app Y) (ψ.app Z) _).trans
      (leftQuantumTrace_eq_closure (ψ.app Y) _).symm
  rw [close, scaled, positiveTrace_smul, negativeLoop_simple k ψ X Y, positiveTrace_smul]
  erw [positiveTrace_id k ψ Y]

/-- EGNO (8.71) for arbitrary braided fusion categories, including those
without a specified pivotal or spherical structure. -/
theorem normalizedS_product [Fintype (SimpleClass C)] (X Y Z : C) [Simple X] [Simple Y] [Simple Z] :
    normalizedS k ψ X Y * normalizedS k ψ X Z =
      ∑ i : SimpleClass C, normalizedFusion k ψ Y Z i.rep * normalizedS k ψ X i.rep := by
  let U := Y ⊗ Z
  let L := negativeLoop k ψ X
  let f := (tensorDefect k ψ Y Z).hom
  let w (i : SimpleClass C) := LinearMap.trace k _ (Linear.rightComp k i.rep f)
  have cmp (i : SimpleClass C) : Linear.rightComp k i.rep (L.app U ≫ f) =
      (leftDim k ψ X * normalizedS k ψ X i.rep) • Linear.rightComp k i.rep f := by
    ext g
    change g ≫ L.app U ≫ f = (leftDim k ψ X * normalizedS k ψ X i.rep) • (g ≫ f)
    have nat : g ≫ L.app U = L.app i.rep ≫ g := L.naturality (show i.rep ⟶ U from g)
    rw [← Category.assoc, nat]
    change (L.app i.rep ≫ g) ≫ f = _
    rw [negativeLoop_simple k ψ X i.rep]
    change (((leftDim k ψ X * normalizedS k ψ X i.rep) • 𝟙 i.rep) ≫ (show i.rep ⟶ U from g)) ≫ f = _
    simp only [Linear.smul_comp, Category.id_comp]
  have h := positiveTrace_blocks k ψ U (L.app U ≫ f)
  simp_rw [cmp, map_smul, smul_eq_mul] at h
  have close := tensor_loop_trace k ψ X Y Z
  dsimp only at close
  have eq : positiveTrace k ψ (L.app U ≫ f) =
      quantumDimension k (L.app U ≫ ((ψ.app Y ⊗ᵢ ψ.app Z) ≪≫ doubleDualTensor Y Z).hom) := by
    unfold positiveTrace
    apply congrArg
    dsimp only [U, f, tensorDefect, Iso.trans_hom]
    simp only [Category.assoc, Iso.symm_hom, Functor.id_obj]
    rw [show (ψ.app (Y ⊗ Z)).inv ≫ ψ.hom.app (Y ⊗ Z) = 𝟙 _ from (ψ.app _).inv_hom_id,
      Category.comp_id]
  rw [eq,close] at h
  apply mul_left_cancel₀ (mul_ne_zero (leftDim_ne_zero k ψ X)
    (mul_ne_zero (rightDim_ne_zero k ψ Y) (rightDim_ne_zero k ψ Z)))
  rw [Finset.mul_sum]
  calc
    _ = ∑ i : SimpleClass C, rightDim k ψ i.rep * ((leftDim k ψ X * normalizedS k ψ X i.rep) * w i) := by
      rw [← h]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [normalizedFusion, w, f]
      field_simp [rightDim_ne_zero k ψ Y, rightDim_ne_zero k ψ Z]

end CatLib.BraidedFusionTrace
