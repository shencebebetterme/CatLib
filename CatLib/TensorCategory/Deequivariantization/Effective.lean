/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:24:17 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Descent
public import CatLib.CategoryTheory.Abelian.EssentialImageDescent

/-! # Effective Galois descent in arbitrary characteristic

A monic unit suffices. After postcomposing the coface identity with the
cokernel of the generators in the first slot, the other side detects
factorization through the generators. Presentations by induced free
modules then give essential surjectivity.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory Limits MonObj EquivariantObject
set_option backward.isDefEq.respectTransparency false

variable {C G : Type*} [Category* C] [MonoidalCategory C] [Group G]
  [Finite G] [Abelian C] [MonoidalPreadditive C] [RigidCategory C]
  (A : Mon C) (ρ : G →* End A) [IsIso (canonicalMap A ρ)] [Mono η[A.X]]

omit [Finite G] [IsIso (canonicalMap A ρ)] [MonoidalPreadditive C] in
theorem generators_mono (X : C) : Mono (generators A X) := by
  let := (tensorLeftAdjunction X Xᘁ).isRightAdjoint
  have : Mono (X ◁ η[A.X]) := inferInstanceAs (Mono ((tensorLeft X).map η[A.X]))
  unfold generators
  infer_instance

attribute [local instance] generators_mono

theorem fixed_cokernel {X Y : C} (f : X ⟶ Y ⊗ A.X)
    (hf : ∀ g, f ≫ Y ◁ actHom A ρ g = f) :
    f ≫ cokernel.π (generators A Y) = 0 := by
  have e : f ≫ generators A Y ▷ A.X = f ≫ generators A (Y ⊗ A.X) := by
    apply (cancel_mono (α_ Y A.X A.X).hom).mp
    rw [Category.assoc, Category.assoc]
    convert equal_cofaces A ρ f hf using 2
    · unfold generators
      monoidal
    · unfold generators
      monoidal
  apply (cancel_mono (generators A (cokernel (generators A Y)))).mp
  rw [zero_comp, Category.assoc, ← generators_natural, ← Category.assoc, ← e,
    Category.assoc, ← comp_whiskerRight, cokernel.condition,
    MonoidalPreadditive.zero_whiskerRight, comp_zero]

/-- Equivariance detects morphisms of the original category. -/
def effectiveFullyFaithful : (comparison A ρ).FullyFaithful := by
  letI := action A ρ
  exact {
    preimage {X Y} f := Abelian.monoLift (generators A Y) _
      (fixed_cokernel A ρ _ (image_generators_fixed A ρ f))
    map_preimage {X Y} f := by
      apply EquivariantObject.Hom.ext
      apply ((RightModules.freeAdjunction A.X).homEquiv X ((rightModuleMonad A.X).free.obj Y)).injective
      simp only [RightModules.freeAdjunction, Monad.adj, Adjunction.mkOfHomEquiv_homEquiv,
        Equiv.coe_fn_mk]
      change generators A X ≫ (Abelian.monoLift (generators A Y) (generators A X ≫ f.hom.f)
        (fixed_cokernel A ρ _ (image_generators_fixed A ρ f))) ▷ A.X =
        generators A X ≫ f.hom.f
      rw [generators_natural, Abelian.monoLift_comp]
    preimage_map {X Y} f := by
      apply (cancel_mono (generators A Y)).mp
      rw [Abelian.monoLift_comp, ← generators_natural]
      rfl }

local notation "T" => rightModuleMonad A.X
local notation "D" => RightModules A.X

/-- Descent using equivariant presentations, without a splitting of the
algebra unit or an assumption on the order of the group. -/
def effective : C ≌ EquivariantModules A ρ := by
  letI := action A ρ
  let J := comparison A ρ
  let U := forget G (RightModules A.X)
  let a := (RightModules.freeAdjunction A.X).comp (inductionAdjunction G (D))
  let := (RightModules.freeAdjunction A.X).isLeftAdjoint
  let : J.Full := (effectiveFullyFaithful A ρ).full
  let : J.Faithful := (effectiveFullyFaithful A ρ).faithful
  let : J.PreservesZeroMorphisms := by
    constructor
    intro X Y
    apply EquivariantObject.Hom.ext
    exact (T).free.map_zero X Y
  let cp {X Y : C} (f : X ⟶ Y) : PreservesColimit (parallelPair f 0) J := by
    let : PreservesColimit (parallelPair f 0) (J ⋙ U) :=
      inferInstanceAs (PreservesColimit (parallelPair f 0) (T).free)
    exact preservesColimit_of_reflects_of_preserves J U
  let : J.EssSurj := by
    constructor
    intro Y
    exact mem_essImage_of_covering_family J (𝟭 _) ((T).free ⋙ induction G (D)).obj
      (fun Z => ⟨_, a.counit.app Z, inferInstance⟩)
      (fun X => ⟨X ⊗ A.X, ⟨freeInductionIso A ρ X⟩⟩) Y
  let : J.IsEquivalence := {}
  exact J.asEquivalence

end CatLib.GaloisAlgebra
