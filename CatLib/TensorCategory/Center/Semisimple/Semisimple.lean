/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.Fusion.Rigid
public import CatLib.TensorCategory.Center.Semisimple.Projector
public import CatLib.Modular.SplitFamily
public import CatLib.TensorCategory.RegularSemisimple

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# Semisimplicity of the Drinfeld centre

The centre of a fusion category over an algebraically closed field is semisimple once the sum
of the products of the left and right traces of isomorphisms of the simple objects with their
double duals is nonzero.
-/

open CategoryTheory MonoidalCategory Limits

namespace CatLib.FusionCategory

universe w v u

/-- In a semisimple abelian category every morphism has a generalised inverse. -/
theorem exists_generalisedInverse {C : Type u} [Category.{v} C] [Abelian C]
    [HasSchurDecomposition C] {A B : C} (f : A ⟶ B) : ∃ g : B ⟶ A, f ≫ g ≫ f = f := by
  obtain ⟨r₁, hr₁⟩ := HasSimpleBiproducts.exists_retract_of_epi (Abelian.factorThruImage f)
  obtain ⟨r₂, hr₂⟩ := HasSimpleBiproducts.exists_retract_of_mono (Abelian.image.ι f)
  refine ⟨r₂.r ≫ r₁.i, ?_⟩
  have hf : r₁.r ≫ r₂.i = f := by rw [hr₁, hr₂, Abelian.image.fac]
  calc f ≫ (r₂.r ≫ r₁.i) ≫ f = (r₁.r ≫ r₂.i) ≫ (r₂.r ≫ r₁.i) ≫ (r₁.r ≫ r₂.i) := by rw [hf]
    _ = r₁.r ≫ r₂.i := by simp
    _ = f := hf

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

instance finite_hom_drinfeldCenter (X Y : Center C) : Module.Finite k (X ⟶ Y) :=
  Module.Finite.of_injective ((Center.forget C).mapLinearMap k)
    (Center.forget C).map_injective

namespace Center
open CategoryTheory.Center

variable [IsAlgClosed k] [Finite (SimpleClass C)]
  {ψ : ∀ s : SimpleClass C, s.rep ≅ ((s.repᘁ)ᘁ : C)}

/-- If the sum over the simple classes of left times right dimension is nonzero, every morphism
of the centre has a generalised inverse. -/
theorem exists_generalisedInverse (δ e : SimpleClass C → k)
    (hδ : ∀ s, inverseQuantumTrace (ψ s).inv = δ s • 𝟙 (𝟙_ C))
    (he : ∀ s, quantumTraceToDoubleDual (ψ s).hom = e s • 𝟙 (𝟙_ C))
    (hD : ∑ᶠ s, δ s * e s ≠ 0) {X Y : Center C} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  cases nonempty_fintype (SimpleClass C)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := fun h =>
    (zero_ne_one : (0 : k) ≠ 1) ((HasScalarEnd.bijective_smul_id (X := 𝟙_ C)).1 (by simp [h]))
  have : HasSchurDecomposition C :=
    IsMultifusionCategory.schur (k := k)
  exact exists_pseudoInverse (isSplittingFamily_simpleRep k) h1 hδ e he
    (by rwa [← finsum_eq_sum_of_fintype]) (fun g => CatLib.FusionCategory.exists_generalisedInverse g) f

/-- The centre is semisimple if the dimension of `C` is nonzero. -/
theorem isSemisimpleCategory [IsIdempotentComplete (Center C)]
    (δ e : SimpleClass C → k)
    (hδ : ∀ s, inverseQuantumTrace (ψ s).inv = δ s • 𝟙 (𝟙_ C))
    (he : ∀ s, quantumTraceToDoubleDual (ψ s).hom = e s • 𝟙 (𝟙_ C))
    (hD : ∑ᶠ s, δ s * e s ≠ 0) : HasSchurDecomposition (Center C) :=
  isSemisimpleCategory_of_generalisedInverse k fun f =>
    exists_generalisedInverse k δ e hδ he hD f

end Center

end CatLib.FusionCategory
