/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:03:29 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardTensor

/-!
# Arrows out of a relative product

The multiplication arrow of a balanced pairing determines that pairing
up to a balanced bimodule isomorphism. Every arrow occurs, even for a
target specified independently of the two inputs.

See quantum-topology R1248 (4934c65), copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.BrauerPicard
open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {M N P : BrauerPicard k C}
local notation "𝒯" => transportFunctor k C

/-- Pairings for the original actions of three bimodules. -/
abbrev Pairing (M N P : BrauerPicard k C) :=
  BimoduleTensorProduct.{u,u+1} k C C C M.val.carrier N.val.carrier P.val.carrier

/-- Compare a given product to the one used by the monoidal structure. -/
def ofProduct (T : Pairing M N P) : M ⊗ N ⟶ P :=
  (𝒯).preimage ((Functor.Monoidal.μIso (𝒯) M N).inv ≫ (multiplication T).hom)

@[reassoc] theorem map_ofProduct (T : Pairing M N P) :
    μ (𝒯) M N ≫ (𝒯).map (ofProduct T) = (multiplication T).hom := by
  unfold ofProduct
  rw [Functor.map_preimage]
  exact Iso.hom_inv_id_assoc (Functor.Monoidal.μIso (𝒯) M N) _

@[simp] theorem ofProduct_relativeProduct (M N : BrauerPicard k C) :
    ofProduct (relativeProduct M N) = 𝟙 (M ⊗ N) := by
  apply (𝒯).map_injective
  apply (cancel_epi (μ (𝒯) M N)).mp
  rw [map_ofProduct,CategoryTheory.Functor.map_id,Category.comp_id]
  rfl

theorem ofProduct_eq_iff (T U : Pairing M N P) :
    ofProduct T = ofProduct U ↔ T.IsEquivalent U := by
  rw [← (𝒯).map_injective.eq_iff,← cancel_epi (μ (𝒯) M N),
    map_ofProduct,map_ofProduct,
    (realizes_multiplication T).isEquivalent_iff (realizes_multiplication U) P.property]
  exact ⟨fun h => congrArg comparison h,fun h =>
    hom_ext fun Z => NatTrans.congr_app (congrArg Iso.hom h) Z⟩

variable {P' : BrauerPicard k C}

/-- Postcomposition of the pairing corresponds to composition in the groupoid. -/
theorem ofProduct_changeTarget (T : Pairing M N P)
    (e : BimoduleCategoryEquivalence C C P.val.carrier P'.val.carrier) :
    letI := P.val.functor_linear P'.val e.functor
    ofProduct (T.ofTargetEquivalence e) = ofProduct T ≫ ofEquivalence e := by
  let := P.val.functor_linear P'.val e.functor
  have r := (realizes_multiplication T).changeTarget
    (P.property.translation.changeIso P'.property.translation e) e
    (P.property.translation.changeIso_preservedBy P'.property.translation e)
  have a := ((realizes_multiplication (T.ofTargetEquivalence e)).isEquivalent_iff r P'.property).mp
    ⟨_,.refl (T.ofTargetEquivalence e).outer⟩
  apply (𝒯).map_injective
  apply (cancel_epi (μ (𝒯) M N)).mp
  rw [map_ofProduct,Functor.map_comp,map_ofProduct_assoc]
  exact hom_ext fun Z => NatTrans.congr_app (congrArg Iso.hom a) Z

theorem ofProduct_surjective : Function.Surjective (ofProduct (M := M) (N := N) (P := P)) := by
  intro f
  obtain ⟨e,rfl⟩ := ofEquivalence_surjective f
  let := (M ⊗ N).val.functor_linear P.val e.functor
  exact ⟨_,(ofProduct_changeTarget (relativeProduct M N) e).trans
    (by rw [ofProduct_relativeProduct,Category.id_comp])⟩

variable (M N P)

/-- Classes of universal pairings are exactly the arrows out of the tensor. -/
def productEquiv :
    Quotient (BimoduleTensorProduct.pairingSetoid M.val N.val P.val) ≃ (M ⊗ N ⟶ P) :=
  Equiv.ofBijective (Quotient.lift ofProduct (fun T U => (ofProduct_eq_iff T U).mpr)) (by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b fun T U h => ?_
      exact Quotient.sound ((ofProduct_eq_iff T U).mp h)
    · intro f
      obtain ⟨T,h⟩ := ofProduct_surjective f
      exact ⟨Quotient.mk _ T,h⟩)

@[simp] theorem productEquiv_mk (T : Pairing M N P) :
    productEquiv M N P (Quotient.mk _ T) = ofProduct T := rfl

end CatLib.BrauerPicard
