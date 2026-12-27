/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:10:56 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.SimpleLifts
public import CatLib.TensorCategory.Pivotal.PairMultiplicity
public import CatLib.TensorCategory.Sphericalization.SphericalDescent

/-!
# Normalizing double-dual comparisons by simple dimensions

Every nonzero scalar on a simple class occurs as the quantum dimension
of exactly one lift. These isomorphisms extend naturally over direct sums.
Monoidality is a separate condition on tensor products.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

/-- Prescribed nonzero scalar dimensions on simple classes determine
a comparison with the double dual, natural on all objects. -/
theorem exists_comparison_of_dimensions (w : SimpleClass C → k) (nz : ∀ i, w i ≠ 0) :
    ∃ j : 𝟭 C ≅ doubleDual C, ∀ i : SimpleClass C, quantumDimension k (j.hom.app i.rep) = w i := by
  let e := fun i : SimpleClass C => simpleDoubleDualIso k i
  let d := fun i => quantumDimension k (e i).hom
  have hn (i) : d i ≠ 0 := simple_quantumDimension_ne_zero k (e i)
  let s (i) := scaleIso k (e i) (w i / d i) (div_ne_zero (nz i) (hn i))
  obtain ⟨j,hj⟩ := exists_natIso_extending_simples k (F := doubleDual C) s
  refine ⟨j, fun i => ?_⟩
  rw [hj]
  change quantumDimensionLinear k i.rep ((w i / d i) • (e i).hom) = w i
  rw [map_smul]
  exact div_mul_cancel₀ _ (hn i)

omit [IsAlgClosed k] in
/-- Equality of the dimensions of dual simple objects suffices for sphericity. -/
theorem spherical_of_simple_dimensions (p : PivotalStructure C)
    (h : ∀ (X : C) [Simple X], pivotalDimension k p X = pivotalDimension k p (Xᘁ : C)) :
    p.IsSpherical := by
  intro X
  obtain ⟨n, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) X
  let (i : Fin n) : Simple (V i) := hV i
  let e' := (dualIso e).symm ≪≫ rightDualBiproductIso V
  apply (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.injective
  change pivotalDimension k p X = pivotalDimension k p (Xᘁ : C)
  have iso {A B : C} (t : A ≅ B) : pivotalDimension k p A = pivotalDimension k p B :=
    congrArg (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (pivotalDimension_iso p t)
  rw [iso e, iso e', pivotalDimension_biproduct, pivotalDimension_biproduct]
  exact Finset.sum_congr rfl fun i _ => h (V i)

namespace PivotalPair

/-- Isomorphic simples with the same trace have intertwining lifts on every morphism. -/
theorem homSpace_of_trace_eq (X Y : PivotalPair C) [Simple X.obj] [Simple Y.obj]
    (h : quantumDimension k X.lift.hom = quantumDimension k Y.lift.hom)
    (f : X.obj ⟶ Y.obj) : f ∈ homSpace k X Y := by
  change f ≫ Y.lift.hom = X.lift.hom ≫ (doubleDual C).map f
  by_cases hz : f = 0
  · simp [hz]
  have : IsIso f := (isIso_iff_nonzero f).mpr hz
  let e := asIso f
  let s := e ≪≫ Y.lift ≪≫ (doubleDual C).mapIso e.symm
  have eq : f ≫ Y.lift.hom = s.hom ≫ (doubleDual C).map f := by
    change e.hom ≫ _ = _ ≫ (doubleDual C).map e.hom
    simp [s]
  have hs := quantumDimension_conjugate k e s.hom Y.lift.hom eq
  rw [simpleLift_eq_of_trace_eq k s X.lift (hs.trans h.symm)] at eq
  exact eq

/-- If the rotated channel is between simples of equal trace, every
morphism of the original channel intertwines the chosen double duals. -/
theorem homSpace_tensor_of_trace_eq (X Y Z : PivotalPair C)
    [Simple ((dual Y ⊗ X).obj)] [Simple Z.obj]
    (h : quantumDimension k (dual Y ⊗ X).lift.hom = quantumDimension k Z.lift.hom)
    (f : X.obj ⟶ Y.obj ⊗ Z.obj) : f ∈ homSpace k X (Y ⊗ Z) := by
  let e := tensorLeftHomEquiv X.obj Y.obj (Y.objᘁ) Z.obj
  have m := homSpace_of_trace_eq k (dual Y ⊗ X) Z h (e.symm f)
  have hm := (homReciprocity k X Y Z ⟨_,m⟩).property
  change e (e.symm f) ∈ homSpace k X (Y ⊗ Z) at hm
  rwa [e.apply_symm_apply] at hm

end PivotalPair

/-- A test for monoidality at a pair of simple objects. Suppose every
summand of the product has trace one and becomes simple under the
Frobenius reciprocity rotation. If the traces multiply, the comparison
with the double dual is monoidal on this product. -/
theorem tensor_of_simple_rotation (j : 𝟭 C ≅ doubleDual C) (U V : C) [Simple U] [Simple V]
    (mul : quantumDimension k (j.hom.app U) * quantumDimension k (j.hom.app V) =
      quantumDimension k (j.hom.app (U ⊗ V)))
    (h : ∀ i : SimpleClass C, ∀ t : i.rep ⟶ U ⊗ V, t ≠ 0 →
      Simple ((Uᘁ : C) ⊗ i.rep) ∧ quantumDimension k (j.hom.app i.rep) = 1) :
    j.hom.app (U ⊗ V) = (j.hom.app U ⊗ₘ j.hom.app V) ≫ (doubleDualTensor U V).hom := by
  let Y : PivotalPair C := ⟨U, j.app U⟩
  let Z : PivotalPair C := ⟨V, j.app V⟩
  let W := PivotalPair.dual Y
  let : Simple W.obj := simple_rightDual k U
  let : Simple Z.obj := inferInstanceAs (Simple V)
  let c := quantumDimension k Z.lift.hom / quantumDimension k W.lift.hom
  have nz : c ≠ 0 := div_ne_zero (simple_quantumDimension_ne_zero k Z.lift)
    (simple_quantumDimension_ne_zero k W.lift)
  suffices eq : (j.hom.app U ⊗ₘ j.hom.app V) ≫ (doubleDualTensor U V).hom =
      c • j.hom.app (U ⊗ V) by
    have nz' : quantumDimension k (j.hom.app (U ⊗ V)) ≠ 0 := by
      rw [← mul]
      exact mul_ne_zero (simple_quantumDimension_ne_zero k (X := U) (j.app U))
        (simple_quantumDimension_ne_zero k (X := V) (j.app V))
    have he := congrArg (quantumDimensionLinear k _) eq
    rw [map_smul, quantumDimensionLinear_apply, quantumDimensionLinear_apply,
      quantumDimension_tensor k (X := U) (Y := V) (j.hom.app U) (j.hom.app V),
      mul, smul_eq_mul] at he
    rw [eq, mul_right_cancel₀ nz' (he.symm.trans (one_mul _).symm), one_smul]
  apply FusionCenter.hom_ext_from_simple k
  intro l t
  by_cases ht : t = 0
  · simp [ht]
  obtain ⟨sim, d⟩ := h l t ht
  let X : PivotalPair C := ⟨l.rep, FusionCenter.scaleIso k (j.app _) c nz⟩
  let : Simple (PivotalPair.dual Y ⊗ X).obj := sim
  have hx : quantumDimension k X.lift.hom = c := by
    change quantumDimensionLinear k _ (c • j.hom.app l.rep) = c
    rw [map_smul, quantumDimensionLinear_apply, d, smul_eq_mul, mul_one]
  have eq : quantumDimension k (W ⊗ X).lift.hom = quantumDimension k Z.lift.hom := by
    refine (quantumDimension_tensor k W.lift.hom X.lift.hom).trans ?_
    rw [hx]
    exact mul_div_cancel₀ _ (simple_quantumDimension_ne_zero k W.lift)
  have lift := PivotalPair.homSpace_tensor_of_trace_eq k X Y Z eq t
  change t ≫ (Y ⊗ Z).lift.hom = (c • j.hom.app l.rep) ≫ (doubleDual C).map t at lift
  rw [Linear.smul_comp, ← j.hom.naturality] at lift
  rw [Linear.comp_smul]
  exact lift

end CatLib.FusionCenter
