/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:36:13 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenLevelOne

/-! # Fibers of the forgetful maps for the odd adjoint rule

The braiding fiber is canonically identified with actual braidings on
any representative. No quotient by an automorphism group remains.
Forgetting the ribbon is bijective, including on the modular subfamily.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
universe u v

variable {ℓ : ℕ} (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)
local notation "H" => evenTable_laws ℓ

theorem even_forget_braiding_parameter
    (q : Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ H)) :
    ((even_tensor_classes odd pos).classesEquiv (BraidedRealization.forgetBraiding ℂ H q)).val =
      -((even_braided_classes odd pos).classesEquiv q).val -
      ((even_braided_classes odd pos).classesEquiv q).val⁻¹ := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep q
  exact evenLoop_eq odd pos P

theorem even_forget_ribbon_parameter
    (q : Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ H)) :
    (even_braided_classes odd pos).classesEquiv (RibbonRealization.forgetRibbon ℂ H q) =
      (even_ribbon_classes odd pos).classesEquiv q := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep q
  rfl

include odd

/-- Actual braidings, with equality of structures, parametrize the lifts
of the tensor class of the supplied realization. -/
def evenBraidingFiber (P : Realization.{u,v,0} ℂ H) :
    BraidedCategory P.C ≃ {q // BraidedRealization.forgetBraiding ℂ H q =
      Quotient.mk (Realization.tensorSetoid ℂ H) P} := by
  refine (Equiv.ofBijective (Quotient.mk P.braidingSetoid) ⟨?_, Quotient.mk_surjective⟩).trans
    P.braidingClasses
  intro b c t
  exact even_odd_braiding_eq_of_equiv odd P.labels P.table_eq b c
    ((BraidedRealization.braidedSetoid_iff (P.withBraiding b) (P.withBraiding c)).mp
      (Quotient.exact (s := P.braidingSetoid) t))

theorem even_braiding_fiber (q : Quotient (Realization.tensorSetoid.{u,v,0} ℂ H)) :
    Nat.card {x // BraidedRealization.forgetBraiding ℂ H x = q} = (if ℓ = 1 then 1 else 2) := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep q
  exact (Nat.card_congr (evenBraidingFiber odd P).symm).trans
    (even_fixed_counts odd P.labels P.table_eq).1

/-- The actual map forgetting the ribbon, in arbitrary universes. -/
def evenForgetRibbon :
    Quotient (RibbonRealization.ribbonSetoid.{u,v,0} ℂ H) ≃
      Quotient (BraidedRealization.braidedSetoid.{u,v,0} ℂ H) := by
  refine Equiv.ofBijective (RibbonRealization.forgetRibbon ℂ H) ⟨?_,?_⟩
  · intro x y
    obtain ⟨P,rfl⟩ := Quotient.exists_rep x
    obtain ⟨Q,rfl⟩ := Quotient.exists_rep y
    rw [RibbonRealization.forgetRibbon_mk,RibbonRealization.forgetRibbon_mk,Quotient.eq,
      BraidedRealization.braidedSetoid_iff,Quotient.eq,RibbonRealization.ribbonSetoid_iff]
    let := even_unique_pivot odd P.labels P.table_eq
    exact (P.ribbon.ribbon_iff_braided_of_unique_pivot ℂ Q.ribbon).mpr
  · intro q
    obtain ⟨P,rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk _ ⟨P,(even_odd_ribbon odd P.labels P.table_eq).some⟩,rfl⟩

/-- Nondegeneracy imposes no extra condition on braided realizations. -/
def evenNondegenerateClasses :
    Quotient (BraidedRealization.nondegenerateSetoid.{u,v} H) ≃
      Quotient (BraidedRealization.braidedSetoid.{u,v,0} ℂ H) :=
  BraidedRealization.nondegenerateClassesEquiv H
    (fun P => even_odd_nondegenerate odd P.labels P.table_eq)

/-- Every ribbon structure on the given fusion table is modular. -/
def evenModularClasses :
    Quotient (RibbonRealization.modularSetoid.{u,v} H) ≃
      Quotient (RibbonRealization.ribbonSetoid.{u,v,0} ℂ H) :=
  RibbonRealization.modularClassesEquiv H fun P => by
    let := BraidedFusionCategory.ofExisting ℂ P.C
    exact P.ribbon.isModular_of_isMugerNondegenerate ℂ
      (even_odd_nondegenerate odd P.labels P.table_eq)

/-- Every modular class is distinguished by its underlying nondegenerate
braided class and each such class has a modular lift. -/
def evenForgetModularRibbon :
    Quotient (RibbonRealization.modularSetoid.{u,v} H) ≃
      Quotient (BraidedRealization.nondegenerateSetoid.{u,v} H) :=
  ((evenModularClasses odd).trans (evenForgetRibbon odd)).trans (evenNondegenerateClasses odd).symm

theorem evenForgetModularRibbon_apply
    (q : Quotient (RibbonRealization.modularSetoid.{u,v} H)) :
    evenForgetModularRibbon odd q = RibbonRealization.forgetModularRibbon H q := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep q
  rfl

omit odd in
private theorem cardinal_fiber_of_bijective {X Y : Type*} {f : X → Y}
    (hf : Function.Bijective f) (y : Y) : Nat.card {x // f x = y} = 1 := by
  obtain ⟨x,hx⟩ := hf.surjective y
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b => Subtype.ext (hf.injective (a.property.trans b.property.symm))⟩,⟨⟨x,hx⟩⟩⟩

theorem even_ribbon_fiber (q : Quotient (BraidedRealization.braidedSetoid.{u,v,0} ℂ H)) :
    Nat.card {x // RibbonRealization.forgetRibbon ℂ H x = q} = 1 :=
  cardinal_fiber_of_bijective (evenForgetRibbon odd).bijective q

theorem even_modular_fiber (q : Quotient (BraidedRealization.nondegenerateSetoid.{u,v} H)) :
    Nat.card {x // RibbonRealization.forgetModularRibbon H x = q} = 1 := by
  apply cardinal_fiber_of_bijective
  rw [← funext (evenForgetModularRibbon_apply odd)]
  exact Equiv.bijective _

theorem even_ribbon_tensor_fiber (q : Quotient (Realization.tensorSetoid.{u,v,0} ℂ H)) :
    Nat.card {x // BraidedRealization.forgetBraiding ℂ H (RibbonRealization.forgetRibbon ℂ H x) = q}
      = (if ℓ = 1 then 1 else 2) :=
  (Nat.card_congr ((evenForgetRibbon odd).subtypeEquiv
    (q := fun y => BraidedRealization.forgetBraiding ℂ H y = q) (fun _ => Iff.rfl))).trans
    (even_braiding_fiber odd q)

theorem even_nondegenerate_tensor_fiber (q : Quotient (Realization.tensorSetoid.{u,v,0} ℂ H)) :
    Nat.card {x // BraidedRealization.forgetBraiding ℂ H (evenNondegenerateClasses odd x) = q}
      = (if ℓ = 1 then 1 else 2) :=
  (Nat.card_congr ((evenNondegenerateClasses odd).subtypeEquiv
    (q := fun y => BraidedRealization.forgetBraiding ℂ H y = q) (fun _ => Iff.rfl))).trans
    (even_braiding_fiber odd q)

theorem even_modular_tensor_fiber (q : Quotient (Realization.tensorSetoid.{u,v,0} ℂ H)) :
    Nat.card {x // BraidedRealization.forgetBraiding ℂ H
      (RibbonRealization.forgetRibbon ℂ H (evenModularClasses odd x)) = q} =
        (if ℓ = 1 then 1 else 2) :=
  (Nat.card_congr ((evenModularClasses odd).subtypeEquiv
    (q := fun y => BraidedRealization.forgetBraiding ℂ H (RibbonRealization.forgetRibbon ℂ H y) = q)
    (fun _ => Iff.rfl))).trans (even_ribbon_tensor_fiber odd q)

end CatLib.SlTwo
