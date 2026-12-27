/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:46:50 +08:00
-/
import CatLib.FusionCategory.Morita.PicardProductAction

/-! The coefficient of a relative product of two Picard automorphisms. -/

open CategoryTheory CatLib
open CatLib.PicardModule CatLib.PicardClasses CatLib.BraidedAutEquivClass
universe u z
noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C) (M N : PicardModule k C)
    (e : ModuleEquivalence C M.carrier M.carrier)
    (d : ModuleEquivalence C N.carrier N.carrier)

example : ∃ g : ModuleEquivalence C (M.product N).carrier (M.product N).carrier,
    M.IsProductChange N (M.bimoduleEquivalence M e) (N.bimoduleEquivalence N d)
      ((M.product N).bimoduleEquivalence (M.product N) g) ∧
    (M.product N).autEquiv (Aut.of (asIso (ofEquivalence g))) =
      M.autEquiv (Aut.of (asIso (ofEquivalence e))) *
        invertibleAction k C (nondegenerateBoundaryIso k C nd M.cls)
          (N.autEquiv (Aut.of (asIso (ofEquivalence d)))) := by
  obtain ⟨g,hg,_⟩ := exists_productLift.{u,z} M N e d
  exact ⟨g,hg,autEquiv_product.{u,z} M N nd e d g hg⟩

-- In particular, the relative product of arrows works in a small model.
example {D : Type u} [Category.{u} D] [BraidedFusionCategory k D]
    (A B : PicardModule k D)
    (a : ModuleEquivalence D A.carrier A.carrier)
    (b : ModuleEquivalence D B.carrier B.carrier) :
    ∃ g : ModuleEquivalence D (A.product B).carrier (A.product B).carrier,
      A.IsProductChange B (A.bimoduleEquivalence A a) (B.bimoduleEquivalence B b)
        ((A.product B).bimoduleEquivalence (A.product B) g) := by
  obtain ⟨g,hg,_⟩ := exists_productLift.{u,u} A B a b
  exact ⟨g,hg⟩
