/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:51:21 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardComparison
public import CatLib.FusionCategory.Morita.PicardProductAction

/-! # Relative products of arrows in the Picard groupoid

At each pair of objects the automorphisms multiply by the action of the
first Picard boundary. This characterizes the arrow on the universal balanced
product, keeping both outer module structures.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory
universe u z
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C) (M N : PicardModule k C)

local notation "P" => M.product N

/-- The tensor of two automorphisms is exactly the arrow induced by their
positive lifts on the relative product. -/
theorem tensorHom_eq_iff_productChange
    (e : ModuleEquivalence C M.carrier M.carrier)
    (d : ModuleEquivalence C N.carrier N.carrier)
    (g : ModuleEquivalence C (P).carrier (P).carrier) :
    letI := monoidal k C nd
    ofEquivalence e ⊗ₘ ofEquivalence d = ofEquivalence g ↔
      M.IsProductChange N (M.bimoduleEquivalence M e) (N.bimoduleEquivalence N d)
        ((P).bimoduleEquivalence (P) g) := by
  let := monoidal k C nd
  rw [isProductChange_iff_autEquiv.{u,z} M N nd e d g, ← autEquiv_tensor k C nd,
    (P).autEquiv.injective.eq_iff]
  exact ⟨fun h => Aut.ext (Iso.ext h.symm), fun h => congrArg (fun z => z.asIso.hom) h.symm⟩

end CatLib.PicardModule
