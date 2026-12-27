/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:47:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.LiftableTensor
public import CatLib.FusionCategory.Morita.PicardPairingAssoc
public import CatLib.FusionCategory.Morita.PicardPairingUnit

/-! # The Picard categorical group of a braided fusion category

Use positively normalized relative products with the regular module as unit.
The inclusion into the Brauer–Picard groupoid detects every coherence diagram.
The monoidal structures are local choices so they can coexist with the
boundary construction for a nondegenerate category.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

variable (k C)

local notation "F" => toBrauerPicard k C
open BrauerPicard (ofProduct)

/-- The positive bimodules contain a representative for the tensor and the unit. -/
def positiveRepresentatives : TensorRepresentatives (F) where
  tensor := product
  unit := regularRepresentative k C
  tensorIso M N := asIso (ofProduct (positiveProduct.{u,u+1} M N))
  unitIso := (positiveUnitIso k C).symm

/-- All four families of constraints lift. -/
theorem positiveRepresentatives_liftable : (positiveRepresentatives k C).Liftable where
  tensor {M M' N N'} f g := (positiveProduct_isModuleProduct.{u,u+1} M N).lift_change
    (positiveProduct_isModuleProduct.{u,u+1} M' N') f g
  assoc M N L := (positiveProduct_isModuleProduct.{u,u+1} M N).lift_assoc
    (positiveProduct_isModuleProduct.{u,u+1} (M.product N) L)
    (positiveProduct_isModuleProduct.{u,u+1} N L)
    (positiveProduct_isModuleProduct.{u,u+1} M (N.product L))
  left M := (positiveProduct_isModuleProduct.{u,u+1} (regularRepresentative k C) M).lift_leftUnit
  right M := (positiveProduct_isModuleProduct.{u,u+1} M (regularRepresentative k C)).lift_rightUnit

/-- Relative tensor product with the induced right action. -/
@[instance_reducible] def positiveMonoidal : MonoidalCategory (PicardModule k C) :=
  (positiveRepresentatives_liftable k C).monoidal

/-- The inclusion has the selected positive product as its tensor comparison. -/
@[instance_reducible] def toBrauerPicardMonoidal :
    letI := positiveMonoidal k C
    (F).Monoidal :=
  (positiveRepresentatives_liftable k C).functorMonoidal

attribute [local instance] positiveMonoidal toBrauerPicardMonoidal

theorem toBrauerPicard_μ (M N : PicardModule k C) :
    Functor.LaxMonoidal.μ (F) M N = ofProduct (positiveProduct.{u,u+1} M N) := rfl

theorem toBrauerPicard_ε :
    Functor.LaxMonoidal.ε (F) = (positiveUnitIso k C).inv := rfl

/-- Inverses of the module classes witness categorical invertibility. -/
theorem positiveCategoricalGroup : IsCategoricalGroup (PicardModule k C) := by
  refine ⟨inferInstance, fun M => ?_⟩
  let N := Quotient.out M.cls⁻¹
  have h : N.cls = M.cls⁻¹ := Quotient.out_eq _
  have unit (Q : PicardModule k C) (hq : Q.cls = 1) : Nonempty (Q ≅ 𝟙_ (PicardModule k C)) :=
    ⟨asIso ((nonempty_hom_iff Q (regularRepresentative k C)).mpr
      (hq.trans (regularRepresentative_class k C).symm)).some⟩
  exact ⟨N, unit (M.product N) (by rw [product_class, h, mul_inv_cancel]),
    unit (N.product M) (by rw [product_class, h, inv_mul_cancel])⟩

end CatLib.PicardModule
