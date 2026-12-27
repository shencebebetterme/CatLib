/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:43:23 +08:00
-/
module

public import CatLib.FusionCategory.BraidedAutGroupoid
public import CatLib.FusionCategory.Center.IdentityAutTransport
public import CatLib.TensorCategory.Extension.InvertibleCoefficients
public import Mathlib.CategoryTheory.Conj

/-! # Automorphisms in the categorical group of braided autoequivalences

Isotropy is independent of the representative of an autoequivalence class.
Horizontal composition transports the second automorphism through the first
autoequivalence. For a nondegenerate category this gives the action on
invertible objects induced by the underlying functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAut
open CategoryTheory MonoidalCategory MonoidalOpposite BraidedEquivalenceGroupoid

universe w u v
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [BraidedFusionCategory k C]
  {F G : BraidedAut k C}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- Conjugation by a monoidal natural isomorphism preserves the extension
of an automorphism to the identity functor. -/
theorem autEquiv_conj (e : F ≅ G) (a : Aut F) :
    autEquiv G (e.conjAut a) = autEquiv F a := by
  apply TensorIdentityAut.ext_of_equivalence (toLinear G).equiv
  intro X
  change (toIdentityAut G _).app _ = (toIdentityAut F a).app _
  rw [toIdentityAut_app, Iso.conjAut_apply]
  let i : (toLinear F).equiv.functor.obj X ⟶ (toLinear G).equiv.functor.obj X :=
    (natTrans e.hom.unmop).app X
  let j : (toLinear G).equiv.functor.obj X ⟶ (toLinear F).equiv.functor.obj X :=
    (natTrans e.inv.unmop).app X
  have h : j ≫ i = 𝟙 _ :=
    congrArg (fun t : G ⟶ G => (natTrans t.unmop).app X) e.inv_hom_id
  change j ≫ (natTrans a.asIso.hom.unmop).app X ≫ i = _
  rw [← toIdentityAut_app, ← TensorIdentityAut.naturality, ← Category.assoc, h, Category.id_comp]

/-- Horizontal composition on isotropy groups, in the order corresponding
to first applying G and then F. -/
theorem autEquiv_tensor (a : Aut F) (b : Aut G) :
    autEquiv (F ⊗ G) (Aut.of (a.asIso ⊗ᵢ b.asIso)) =
      autEquiv F a * TensorIdentityAut.transportEquiv (toLinear F).equiv (autEquiv G b) := by
  apply TensorIdentityAut.ext_of_equivalence (toLinear (F ⊗ G)).equiv
  intro X
  rw [mul_comm, TensorIdentityAut.mul_app]
  change (toIdentityAut (F ⊗ G) _).app ((toLinear (F ⊗ G)).equiv.functor.obj X) =
    (TensorIdentityAut.transport (toLinear F).equiv (toIdentityAut G b)).app
      ((toLinear F).equiv.functor.obj ((toLinear G).equiv.functor.obj X)) ≫
    (toIdentityAut F a).app ((toLinear F).equiv.functor.obj ((toLinear G).equiv.functor.obj X))
  rw [toIdentityAut_app, TensorIdentityAut.transport_app, toIdentityAut_app, toIdentityAut_app]
  rfl

attribute [local instance] Abelian.hasFiniteBiproducts
variable [IsAlgClosed k] [CharZero k] (nd : IsMugerNondegenerate C)

/-- The invertible object whose double braiding realizes a given automorphism. -/
def index (F : BraidedAut k C) : Aut F ≃* (Skeleton C)ˣ :=
  (autEquiv F).trans (TensorIdentityAut.monodromyEquiv k nd).symm

@[simp] theorem monodromy_index (a : Aut F) :
    TensorIdentityAut.monodromyEquiv k nd (index nd F a) = autEquiv F a :=
  MulEquiv.apply_symm_apply _ _

@[simp] theorem index_conj (e : F ≅ G) (a : Aut F) :
    index nd G (e.conjAut a) = index nd F a := by
  apply (TensorIdentityAut.monodromyEquiv k nd).injective
  rw [monodromy_index, monodromy_index, autEquiv_conj]

/-- The index of a tensor of automorphisms is given by the action of the
first autoequivalence class on the second index. -/
theorem index_tensor (a : Aut F) (b : Aut G) :
    index nd (F ⊗ G) (Aut.of (a.asIso ⊗ᵢ b.asIso)) =
      index nd F a * BraidedAutEquivClass.invertibleAction k C (cls F) (index nd G b) := by
  apply (TensorIdentityAut.monodromyEquiv k nd).injective
  rw [map_mul, monodromy_index, monodromy_index, autEquiv_tensor]
  congr 1
  exact (congrArg (TensorIdentityAut.transportEquiv (toLinear F).equiv)
    (monodromy_index nd b).symm).trans
      (TensorIdentityAut.monodromyEquiv_natural k nd nd (toLinear F).equiv (index nd G b))

end CatLib.BraidedAut
