/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:06:27 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.TraceConjugation
public import CatLib.FusionCategory.Dimension.NormalizedTrace

/-! # Lifting a normalized comparison to the equivariantization

Conjugation preserves both the normalized cyclic trace and the scalar
quantum trace. Nondegeneracy of the latter forces the normalized comparison
on every equivariant carrier to intertwine all the structure isomorphisms.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.EquivariantObject
open CategoricalGroupAction FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {G C : Type*} [Group G] [Category* C]
    [CategoricalGroupAction G C] [FusionCategory k C] [TensorGroupAction k G C]
    (p : 𝟭 C ≅ doubleDual C)
    (norm : ∀ (X : C) [Simple X], quantumDimension k (p.hom.app X) = 1)

omit [IsAlgClosed k] in
/-- The chosen right mate of an equivariant map has the ordinary right mate
as its underlying map. -/
theorem rightAdjointMate_hom {X Y : EquivariantObject G C} (f : X ⟶ Y) :
    (rightAdjointMate f).hom = rightAdjointMate f.hom := by
  let A := X.obj
  let B := Y.obj
  change (ρ_ (Bᘁ : C)).inv ≫ (𝟙 _ ⊗ₘ η_ A (Aᘁ)) ≫ (𝟙 _ ⊗ₘ (f.hom ⊗ₘ 𝟙 _)) ≫
    (α_ _ _ _).inv ≫ (ε_ B (Bᘁ) ⊗ₘ 𝟙 _) ≫ (λ_ _).hom = _
  simp only [id_tensorHom, tensorHom_id]
  rfl

include norm in
/-- Normalization on the simple objects implies equivariance on every carrier. -/
theorem conjugateCarrier_comparison (g : G) (X : EquivariantObject G C) :
    conjugateCarrier g X ((doubleDual _).obj X) (p.hom.app X.obj) = p.hom.app X.obj := by
  apply quantumDimension_ext k p
  intro a
  obtain ⟨b, rfl⟩ := conjugateCarrier_surjective g X X a
  rw [← conjugateCarrier_comp, quantumDimension_conjugateCarrier]
  change comparisonTrace k p X.obj b = comparisonTrace k p X.obj
    ((X.u g).inv ≫ (act C g).map b ≫ (X.u g).hom)
  rw [comparisonTrace_cyclic, Category.assoc, Iso.hom_inv_id, Category.comp_id, comparisonTrace_map k p norm]

/-- A natural comparison on equivariant objects with precisely the specified
underlying components. -/
def liftNormalizedComparison : 𝟭 (EquivariantObject G C) ≅ doubleDual _ :=
  NatIso.ofComponents (fun X => isoMk (Y := (doubleDual _).obj X) (p.app X.obj) fun g => by
    change (X.u g).hom ≫ p.hom.app X.obj = (act C g).map (p.hom.app X.obj) ≫ _
    have h := conjugateCarrier_comparison k p norm g X
    simpa only [conjugateCarrier, Iso.hom_inv_id_assoc] using
      congrArg (fun f => (X.u g).hom ≫ f) h.symm)
    (fun {X Y} f => by
      apply Hom.ext
      change f.hom ≫ p.hom.app Y.obj = p.hom.app X.obj ≫ (rightAdjointMate (rightAdjointMate f)).hom
      rw [rightAdjointMate_hom, rightAdjointMate_hom]
      exact p.hom.naturality f.hom)

variable [Fintype G] [NeZero (Fintype.card G : k)]

omit [IsAlgClosed k] in
/-- Forgetting an equivariant map into a double dual preserves its scalar trace. -/
theorem quantumDimension_forget {X : EquivariantObject G C} (f : X ⟶ (doubleDual _).obj X) :
    quantumDimension k f.hom = quantumDimension k f := by
  let d := quantumDimension k f
  have eq : (leftQuantumTrace f).asHom = d • 𝟙 (𝟙_ (EquivariantObject G C)) := congrArg End.asHom
    ((TensorCategory.unitEndEquiv (k := k) (C := EquivariantObject G C)).apply_symm_apply _).symm
  apply (TensorCategory.unitEndEquiv (k := k) (C := C)).injective
  rw [show (TensorCategory.unitEndEquiv C k) (quantumDimension k f.hom) = leftQuantumTrace f.hom
    from AlgEquiv.apply_symm_apply ..]
  apply End.ext
  have underlying := congrArg Hom.hom eq
  change η_ X.obj (X.objᘁ) ≫ (f.hom ⊗ₘ 𝟙 _) ≫ ε_ (X.objᘁ : C) ((X.objᘁ : C)ᘁ) = d • 𝟙 _ at underlying
  rw [tensorHom_id] at underlying
  exact underlying

end CatLib.EquivariantObject
