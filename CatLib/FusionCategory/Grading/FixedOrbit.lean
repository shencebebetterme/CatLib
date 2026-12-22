/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:04:32 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.StabilizerMultiplier
public import CatLib.Models.GradedVec.Twist.PointedCenter
public import CatLib.GroupTheory.RootableUnits
public import CatLib.TensorCategory.Module.RestrictAction
public import CatLib.TensorCategory.Module.DualExactAction
public import CatLib.CategoryTheory.Semisimple.FiniteFunctorAdjoint

/-! # A simple fixed by every homogeneous line trivializes the associator -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits GradedVec.SubgroupAlgebra
open scoped MonoidalLeftAction Classical
attribute [local instance] regularLinearModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CommGroup G] [Finite G]
    {ω : G → G → G → kˣ} (hω : IsAssociatorCocycle ω)
    {C : Type*} [Category.{u} C] [FusionCategory k C]
local notation "T" => TwistedGradedVec ω hω

theorem coboundary_of_fixed (F : T ⥤ C) [F.Monoidal] [F.Linear k] [F.Additive]
    (i : SimpleClass C)
    (fixed : ∀ g, Nonempty (F.obj (homogeneousLine ω hω g) ⊗ i.rep ≅ i.rep)) :
    ∃ j : G → G → kˣ, ∀ a b c, ω a b c = j a b * j (a*b) c / (j b c * j a (b*c)) := by
  obtain ⟨pl,pc⟩ := Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) F
  let := RestrictAction.action F C
  let : LinearModuleCategory T C k := {
    additive_left X := inferInstanceAs (actionLeft C (F.obj X)).Additive
    linear_left X := inferInstanceAs ((actionLeft C (F.obj X)).Linear k)
    linear_right m := inferInstanceAs ((F ⋙ actionRight C m).Linear k)
    leftExact_right m := inferInstanceAs (PreservesFiniteLimits (F ⋙ actionRight C m))
    rightExact_right m := inferInstanceAs (PreservesFiniteColimits (F ⋙ actionRight C m)) }
  let := simpleAction ω hω C
  let S := MulAction.stabilizer G i
  have fix (g : G) : g ∈ S := by
    change g • i = i
    obtain ⟨p⟩ := fixed g
    simpa using SimpleClass.of_eq_iff.mpr ⟨simpleActionRep ω hω C g i ≪≫ p⟩
  let rep := fun n : C => ModuleInternalHom.fusionWitness (C := T) k i.rep n
  let : (actionRight T i.rep).Additive := Functor.additive_of_preserves_binary_products _
  let e := (rep i.rep).ofIsoObj (internalEndIsoStabilizer i (rep i.rep)).symm
  let B := ModuleInternalHom.endAlgebra e
  obtain ⟨ψ, hψ, _⟩ := exists_cochain_of_algebra S (Set.toFinite _) hω B.mon
    (end_coefficient_ne_zero ω hω i S _ e)
  exact ⟨fun g h => ψ ⟨g,fix g⟩ ⟨h,fix h⟩, fun a b c =>
    (eq_div_iff_mul_eq').mpr (hψ ⟨a,fix a⟩ ⟨b,fix b⟩ ⟨c,fix c⟩).symm⟩

theorem pointed_center_of_fixed [CharZero k] (F : T ⥤ C) [F.Monoidal] [F.Linear k] [F.Additive]
    (i : SimpleClass C)
    (fixed : ∀ g, Nonempty (F.obj (homogeneousLine ω hω g) ⊗ i.rep ≅ i.rep)) :
    IsPointedTensorCategory (C := Center T) := by
  let := rootableByUnitsOfIsAlgClosed k
  obtain ⟨j,hj⟩ := coboundary_of_fixed hω F i fixed
  refine (CentralLine.pointed_iff hω).mpr ⟨inferInstance,hω.soft_iff.mpr ?_⟩
  intro x y z
  rw [alt₃_formula]
  apply Additive.ofMul.injective
  simp only [hj, mul_comm y x, mul_comm z x, mul_comm z y, ofMul_div, ofMul_mul, ofMul_one]
  abel

end CatLib.TwistedGradedVec
