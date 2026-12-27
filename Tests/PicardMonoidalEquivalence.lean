/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:34:53 +08:00
-/
import CatLib.FusionCategory.Morita.PicardConstraints
import CatLib.FusionCategory.Morita.PicardTensor
import Mathlib.CategoryTheory.Monoidal.Skeleton

noncomputable section
open CatLib CategoryTheory MonoidalCategory PicardModule
attribute [local instance] Abelian.hasFiniteBiproducts

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
universe u v

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

section
variable (C : Type v) [Category.{u} C] [BraidedFusionCategory k C] (nd : IsMugerNondegenerate C)

-- The equivalence and its map on the usual categorical skeleton, with no
-- relationship between the object and morphism universes.
example :
    letI := monoidal k C nd
    ∃ (e : PicardModule k C ≌ BraidedAut k C) (_ : e.functor.Monoidal)
      (φ : Skeleton (PicardModule k C) ≃* Skeleton (BraidedAut k C)),
      ∀ M, φ (toSkeleton M) = toSkeleton (e.functor.obj M) := by
  let := monoidal k C nd
  obtain ⟨e, h, _, _⟩ := picard_equivalent_braidedAutGroupoid k C nd
  exact ⟨e, h, Skeleton.mulEquiv e, fun M => e.functor.mapSkeleton_obj_toSkeleton M⟩

example :
    letI := monoidal k C nd
    IsCategoricalGroup (PicardModule k C) ∧ IsCategoricalGroup (BraidedAut k C) :=
  ⟨PicardModule.isCategoricalGroup k C nd, BraidedAut.isCategoricalGroup k C⟩

example (M : PicardModule k C) (a : Aut M) :
    BraidedAut.index nd _ ((boundaryEquivalence k C nd).functor.mapAut M a) = M.autEquiv a :=
  boundaryEquivalence_aut k C nd M a
end

section
variable (C : Type (max v u)) [Category.{u} C] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C)

-- Exhibit a balanced lift, with both outer module actions, for any pair
-- of module equivalences. No loop or equality of endpoints is assumed.
example (M M' N N' : PicardModule k C) (e : ModuleEquivalence C M.carrier M'.carrier)
    (d : ModuleEquivalence C N.carrier N'.carrier) :
    ∃ b : ModuleEquivalence C (M.product N).carrier (M'.product N').carrier,
      (relativeProduct.{u,v} nd M N).IsProductMap (relativeProduct.{u,v} nd M' N')
        (M.bimoduleEquivalence M' e) (N.bimoduleEquivalence N' d)
        ((M.product N).bimoduleEquivalence (M'.product N') b) := by
  let := monoidal k C nd
  obtain ⟨b, hb⟩ := ofEquivalence_surjective (ofEquivalence e ⊗ₘ ofEquivalence d)
  exact ⟨b, (tensorHom_iff_isProductMap.{u,v} nd e d b).mp hb.symm⟩
end

section
variable (C : Type (u + 1)) [Category.{u} C] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C)

example (M N : PicardModule k C) :
    RelativeDeligneTensorProduct.{u,u+1} (C := C) (M := M.morita.carrier)
      (N := N.morita.carrier) (P := (M.product N).morita.carrier) k :=
  (relativeProduct.{u,u+1} nd M N).toRelativeDeligneTensorProduct

example : BimoduleCategoryEquivalence C C (regularRepresentative k C).morita.carrier C :=
  unitEquivalence.{u,u+1} (k := k) nd
end

#print axioms PicardModule.picard_equivalent_braidedAutGroupoid
#print axioms PicardModule.tensorHom_iff_isProductMap
#print axioms PicardModule.associator_iff_reassociation
#print axioms PicardModule.leftUnitor_iff_isProductMap
#print axioms PicardModule.rightUnitor_iff_isProductMap
