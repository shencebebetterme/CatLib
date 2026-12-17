/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:03:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SeparableFrobenius
public import CatLib.TensorCategory.Reconstruction.TripleComparison

/-! # Coproduct on the endomorphisms of a separable Frobenius functor

The construction of EGNO 5.2.1 still works with a retraction in place
of an isomorphism. Its image of one is the projection onto the split
tensor product of the fibers (EGNO 7.23.11–12).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd.Weak
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct MonoidalCategory.ExternalProduct

set_option backward.isDefEq.respectTransparency false
universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k) [F.LaxMonoidal] [F.OplaxMonoidal]

/-- Apply the tensorator, act on the product fiber, then split the resulting vector. -/
def external : End F →ₗ[k] End (F ⊠ F) where
  toFun a :=
    { asHom := {
      app p := μ F p.1 p.2 ≫ a.asHom.app (p.1 ⊗ p.2) ≫ δ F p.1 p.2
      naturality := by
        intro p q f
        change (F.map f.1 ▷ F.obj p.2 ≫ F.obj q.1 ◁ F.map f.2) ≫ _ =
          _ ≫ (F.map f.1 ▷ F.obj p.2 ≫ F.obj q.1 ◁ F.map f.2)
        rw [← tensorHom_def, μ_natural_assoc, a.asHom.naturality_assoc,
          Category.assoc, Category.assoc, δ_natural] } }
  map_add' a b := by
    refine End.ext (NatTrans.ext (funext fun (X,Y) => ?_))
    change μ F X Y ≫ (a.asHom.app (X ⊗ Y) + b.asHom.app (X ⊗ Y)) ≫ δ F X Y = _
    rw [Preadditive.add_comp, Preadditive.comp_add]
    rfl
  map_smul' r a := by
    refine End.ext (NatTrans.ext (funext fun (X,Y) => ?_))
    change μ F X Y ≫ (r • a.asHom.app (X ⊗ Y)) ≫ δ F X Y = _
    rw [Linear.smul_comp, Linear.comp_smul]
    rfl

theorem external_app (a : End F) (X Y : C) :
    (external k F a).asHom.app (X,Y) = μ F X Y ≫ a.asHom.app (X ⊗ Y) ≫ δ F X Y := rfl

theorem external_mul [IsSeparableFrobenius F] (a b : End F) :
    external k F (a*b) = external k F a * external k F b := by
  refine End.ext (NatTrans.ext (funext fun (X,Y) => ?_))
  change μ F X Y ≫ (b.asHom.app _ ≫ a.asHom.app _) ≫ δ F X Y =
    (μ F X Y ≫ b.asHom.app _ ≫ δ F X Y) ≫ μ F X Y ≫ a.asHom.app _ ≫ δ F X Y
  simp only [Category.assoc, IsSeparableFrobenius.separable_assoc]

/-- Evaluate at the tensor unit between the lax unit and oplax counit. -/
def counit : End F →ₗ[k] k :=
  (η F).hom.comp (endEvaluation F (𝟙_ C) ((ε F).hom 1))

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

/-- Reconstruction of the coproduct via the external endomorphism equivalence. -/
def comul : End F →ₗ[k] End F ⊗[k] End F :=
  (externalEndAlgEquiv k F F).symm.toLinearMap.comp (external k F)

theorem comul_external (a : End F) :
    externalEndAlgEquiv k F F (comul k F a) = external k F a :=
  (externalEndAlgEquiv k F F).apply_symm_apply _

theorem comul_mul [IsSeparableFrobenius F] (a b : End F) :
    comul k F (a*b) = comul k F a * comul k F b := by
  apply (externalEndAlgEquiv k F F).injective
  rw [map_mul (externalEndAlgEquiv k F F), comul_external, comul_external, comul_external, external_mul]

/-- The coproduct acts on pure tensors by the split comparison. -/
theorem comul_apply (a : End F) {X Y : C} (x : F.obj X) (y : F.obj Y) :
    TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y) (comul k F a) =
      (δ F X Y).hom ((a.asHom.app (X ⊗ Y)).hom ((μ F X Y).hom (x ⊗ₜ[k] y))) := by
  rw [← externalEndEvaluation_comp F F x y]
  change ((externalEndAlgEquiv k F F (comul k F a)).asHom.app (X, Y)).hom (x ⊗ₜ[k] y) = _
  rw [comul_external]
  rfl

end CatLib.FiberEnd.Weak
