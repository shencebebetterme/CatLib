/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:40:41 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.HigherIndicators.Arithmetic
public import CatLib.HopfAlgebra.Exponent.SimpleDimension
public import CatLib.HopfAlgebra.Exponent.Center
public import CatLib.FusionCategory.Center.RationalSurjection
public import CatLib.Modular.PeriodCharacters
public import CatLib.NumberTheory.RationalCharacters

/-! # The rational character ring and the exponent field

We use the rationalized Grothendieck ring for rational linear combinations
of irreducible characters. Double modules are represented in the center.
-/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
open HopfAlgebra IntegralPairing HopfExponent
open scoped TensorProduct IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsAlgClosed k] [IsSemisimpleRing H]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance : FusionCategory k (C) := semisimpleFusion k H
variable [CharZero k]
local notation "Z" => Center (C)
attribute [local instance] centerRigid
local instance : FusionCategory k (Z) := FusionCategory.center k (C)


local notation "A" => GrothendieckRing (Z)
local notation "R" => GrothendieckRing (C)
local notation "N" => exponent k H

variable {ζ : k} (prim : IsPrimitiveRoot ζ (exponent k H))

include prim in
/-- Separation by exponent-field-valued characters of the double. -/
theorem double_characters [Fintype (SimpleClass (Z))] :
    ∃ f : A →+* (SimpleClass (Z) → ℚ⟮ζ⟯), Function.Injective f := by
  have : NeZero (N) := ⟨by
    rw [← regular_exponent k (H := H)]
    exact exponent_ne_zero k _⟩
  let h := antipode_sq_eq_one k H
  let p := pivot k H h
  let r := ribbonCenterOfSpherical k p (pivot_spherical k H h)
  have hm : r.IsModular k := centerRibbon_isModular_over k p (pivot_spherical k H h)
  have dim (j : SimpleClass (Z)) : ribbonTrace k r j.rep (𝟙 _) ∈ ℚ⟮ζ⟯ := by
    rw [centerDimension_eq_pivotalDimension_over k p r (centerBraidingTwist_induced p),
      pivot_dim k H h j.rep.1]
    exact natCast_mem _ _
  obtain ⟨f,hf,_⟩ := characters_of_period k r ℚ⟮ζ⟯ prim
    (IntermediateField.mem_adjoin_simple_self ℚ ζ)
    ((center_period k H _).mpr dvd_rfl) dim hm
  exact ⟨f,hf⟩

include prim in
/-- Kashina–Sommerhäuser–Zhu §6.2. -/
theorem rational_double :
    ∃ I : Type (u+1), Finite I ∧ ∃ F : I → IntermediateField ℚ ℚ⟮ζ⟯,
      Nonempty ((ℚ ⊗[ℤ] A) ≃ₐ[ℚ] ∀ i, F i) := by
  let : Finite (SimpleClass (Z)) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass (Z))
  have : Module.Finite ℤ (A) := Module.Finite.of_basis (simpleBasis k)
  obtain ⟨f,hf⟩ := double_characters k H prim
  let : CommRing (A) := { (inferInstance : Ring (A)) with
    mul_comm := fun x y => hf (by rw [map_mul,map_mul,mul_comm]) }
  have : IsArtinianRing (ℚ ⊗[ℤ] A) := IsArtinianRing.of_finite ℚ _
  exact ⟨_, CharacterSubfields.decomposition (CharacterSubfields.lift f)
    (CharacterSubfields.lift_injective f hf) (AlgHom.id ℚ (ℚ ⊗[ℤ] A)) Function.surjective_id⟩

include prim in
/-- Kashina–Sommerhäuser–Zhu §6.3. -/
theorem rational_center :
    let B := Subalgebra.center ℚ (ℚ ⊗[ℤ] R)
    Finite (MaximalSpectrum B) ∧
    ∃ F : MaximalSpectrum B → IntermediateField ℚ ℚ⟮ζ⟯, Nonempty (B ≃ₐ[ℚ] ∀ i, F i) := by
  let : Finite (SimpleClass (Z)) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass (Z))
  let : Finite (SimpleClass (C)) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass (C))
  have : Module.Free ℤ (R) := Module.Free.of_basis (simpleBasis k)
  have : Module.Finite ℤ (A) := Module.Finite.of_basis (simpleBasis k)
  obtain ⟨f,hf⟩ := double_characters k H prim
  exact CharacterSubfields.rational_decomposition f hf (GrothendieckRing.centralForget («C» := C))
    (GrothendieckRing.rationalCentralForget_surjective k)

end CatLib.HigherIndicator
