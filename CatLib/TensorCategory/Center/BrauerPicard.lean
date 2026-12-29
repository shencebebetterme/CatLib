/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:22:30 +08:00
-/
module

public import CatLib.TensorCategory.Center.MoritaClasses
public import CatLib.TensorCategory.Module.CentralProduct
public import Mathlib.Algebra.Group.TransferInstance

/-! # The Brauer–Picard correspondence and multiplication by relative tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClasses
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open MonoidallyIsomorphic
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    {D E : Type*} [Category* D] [Category* E] [FiniteTensorCategory k D]
    [FiniteTensorCategory k E]
attribute [local instance] actionLeft_preservesFiniteColimits

omit [IsAlgClosed k] in
/-- The translations of an actual relative tensor product induce the
composite equivalence of centers, in left-to-right order. -/
theorem transport_product (M : MoritaModule k C D) (N : MoritaModule k D E)
    (P : MoritaModule k C E)
    (T : BimoduleTensorProduct.{v,max u v} k C D E M.carrier N.carrier P.carrier) :
    P.transport.Isomorphic (M.transport.trans N.transport) := by
  let rex (Y : E) : PreservesFiniteColimits (MonoidalRightAction.actionRight P.carrier Y) :=
    (P.dual.equiv.functor.obj (mop Y)).unmop.property.1
  let lin (Y : E) : (MonoidalRightAction.actionRight P.carrier Y).Linear k :=
    (P.dual.equiv.functor.obj (mop Y)).unmop.property.2
  obtain ⟨e⟩ := M.dual.selected_translation
  obtain ⟨d⟩ := N.dual.selected_translation
  obtain ⟨h,_⟩ := T.exists_central_comparison_on_pure (F := M.transport.equiv.functor)
    (G := N.transport.equiv.functor) e d
  exact (P.dual.selected_iff _).mpr ⟨h⟩

variable (k C)

/-- Right-to-left transport, in the order of (44). -/
def brauerPicardEquiv : MoritaClasses k C C ≃ BraidedAutEquivClass k (Center C) :=
  (centerEquiv k C C).trans (Equiv.inv (BraidedAutEquivClass k (Center C)))

/-- Transport the group structure to bimodule classes. The theorem
`mul_of_product` below identifies every relative product with this law. -/
instance group : Group (MoritaClasses k C C) := (brauerPicardEquiv k C).group

/-- Davydov–Nikshych (45) for exact Morita witnesses. -/
def brauerPicard : MoritaClasses k C C ≃* BraidedAutEquivClass k (Center C) :=
  (brauerPicardEquiv k C).mulEquiv

def ofModule (M : MoritaModule k C C) : MoritaClasses k C C := Quotient.mk _ M

theorem brauerPicard_mk (M : MoritaModule k C C) :
    brauerPicard k C (ofModule k C M) = (BraidedAutEquivClass.of M.transport)⁻¹ := rfl

variable {k C}

theorem mul_of_product (M N P : MoritaModule k C C)
    (T : BimoduleTensorProduct.{v,max u v} k C C C M.carrier N.carrier P.carrier) :
    ofModule k C M * ofModule k C N = ofModule k C P := by
  apply (brauerPicard k C).injective
  rw [map_mul,brauerPicard_mk,brauerPicard_mk,brauerPicard_mk,
    BraidedAutEquivClass.of_eq_iff.mpr (transport_product M N P T),
    ← BraidedAutEquivClass.of_mul,mul_inv_rev]

end CatLib.MoritaClasses
