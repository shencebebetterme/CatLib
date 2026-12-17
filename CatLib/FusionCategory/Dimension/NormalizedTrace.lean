/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:03:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalAlgebraCoordinates
public import CatLib.CategoryTheory.Semisimple.CyclicTrace
public import CatLib.CategoryTheory.Abelian.SimpleComponents

/-! # Normalizing left quantum traces on simples

The normalization is a natural double-dual comparison whose trace on every
simple is one. Its cyclic trace on endomorphisms is invariant under all
linear autoequivalences. No monoidality of the comparison is asserted.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- A natural double-dual comparison with left dimension one on each simple. -/
theorem exists_normalized_comparison :
    ∃ p : 𝟭 C ≅ doubleDual C, ∀ (X : C) [Simple X], quantumDimension k (p.hom.app X) = 1 := by
  let := SimpleClass.fintype k C
  let s := simpleDoubleDualIso (C := C) k
  let d (i : SimpleClass C) := quantumDimension k (s i).hom
  have hn (i) : d i ≠ 0 := simple_quantumDimension_ne_zero k (s i)
  let b (i) := scaleIso k (s i) (d i)⁻¹ (inv_ne_zero (hn i))
  obtain ⟨p, hp⟩ := exists_natIso_extending_simples k (F := doubleDual C) b
  refine ⟨p, fun X _ => ?_⟩
  let i := SimpleClass.of X
  let e := SimpleClass.repOfIso X
  rw [← quantumDimension_conjugate k e _ _ (p.hom.naturality e.hom), hp]
  change quantumDimensionLinear k i.rep ((d i)⁻¹ • (s i).hom) = 1
  rw [map_smul]
  exact inv_mul_cancel₀ (hn i)

/-- The cyclic trace on endomorphisms associated to a natural comparison. -/
def comparisonTrace (p : 𝟭 C ≅ doubleDual C) (X : C) : (X ⟶ X) →ₗ[k] k :=
  (quantumDimensionLinear k X).comp (Linear.rightComp k X (p.hom.app X))

omit [IsAlgClosed k] in
theorem comparisonTrace_cyclic (p : 𝟭 C ≅ doubleDual C) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    comparisonTrace k p X (f ≫ g) = comparisonTrace k p Y (g ≫ f) := by
  change (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (leftQuantumTrace ((f ≫ g) ≫ _)) =
    (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (leftQuantumTrace ((g ≫ f) ≫ _))
  rw [Category.assoc, leftQuantumTrace_cyclic f, Category.assoc, ← p.hom.naturality f, Category.assoc]
  rfl

/-- A normalized cyclic trace is preserved by every linear autoequivalence. -/
theorem comparisonTrace_map (p : 𝟭 C ≅ doubleDual C)
    (norm : ∀ (X : C) [Simple X], quantumDimension k (p.hom.app X) = 1)
    (F : C ⥤ C) [F.IsEquivalence] [F.Additive] [F.Linear k] (X : C) (f : X ⟶ X) :
    comparisonTrace k p (F.obj X) (F.map f) = comparisonTrace k p X f := by
  let t (Y : C) := (comparisonTrace k p (F.obj Y)).comp (F.mapLinearMap k (X := Y) (Y := Y))
  apply (IsMultifusionCategory.semisimple (k := k) X).cyclic_trace_ext t (comparisonTrace k p)
    (fun a b => ?_) (fun a b => comparisonTrace_cyclic k p a b) (fun S _ => ?_) f
  · change comparisonTrace k p _ (F.map (a ≫ b)) = comparisonTrace k p _ (F.map (b ≫ a))
    rw [F.map_comp, F.map_comp, comparisonTrace_cyclic]
  · let := simple_obj F S
    change quantumDimension k (F.map (𝟙 S) ≫ _) = quantumDimension k (𝟙 S ≫ _)
    rw [F.map_id, Category.id_comp, Category.id_comp, norm, norm]

/-- The quantum trace pairing with endomorphisms detects every map into
the double dual, not just maps on simple objects. -/
theorem quantumDimension_ext (p : 𝟭 C ≅ doubleDual C) {X : C}
    (f g : X ⟶ (doubleDual C).obj X)
    (test : ∀ a : X ⟶ X, quantumDimension k (a ≫ f) = quantumDimension k (a ≫ g)) : f = g := by
  let := SimpleClass.fintype k C
  apply (cancel_mono (p.inv.app X)).mp
  apply hom_ext_from_simple k
  intro i a
  obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition k X
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro j
  let b := e.hom ≫ biproduct.π _ j
  change ((a ≫ f ≫ p.inv.app X) ≫ e.hom) ≫ _ = ((a ≫ g ≫ p.inv.app X) ≫ e.hom) ≫ _
  by_cases hij : i = v j
  · have h (b' : X ⟶ i.rep) : a ≫ f ≫ p.inv.app X ≫ b' = a ≫ g ≫ p.inv.app X ≫ b' := by
      have test' := test (b' ≫ a)
      unfold quantumDimension at test'
      simp only [Category.assoc, leftQuantumTrace_cyclic b'] at test'
      have equal := (CanonicalAlgebra.trace_injective (X := i.rep) k (p.app i.rep)) test'
      rw [show p.inv.app X ≫ b' = (doubleDual C).map b' ≫ p.inv.app i.rep from (p.inv.naturality b').symm]
      simpa only [Category.assoc] using equal =≫ p.inv.app i.rep
    have eq := h (b ≫ eqToHom (congrArg SimpleClass.rep hij.symm))
    apply (cancel_mono (eqToHom (congrArg SimpleClass.rep hij.symm))).mp
    simpa only [b, Category.assoc] using eq
  · have zero (q : i.rep ⟶ (v j).rep) : q = 0 := by
      by_contra nq
      have := (isIso_iff_nonzero q).mpr nq
      exact hij (by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso q⟩)
    exact (zero _).trans (zero _).symm

end CatLib.FusionCenter
