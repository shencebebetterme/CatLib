/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:05:03 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.SpinBoson
public import CatLib.FusionCategory.ModularHeight.SpinGram

/-! # Comparing endomorphism dimensions after restriction to a boson -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits MonObj RightModules
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

theorem module_hom_le {B : C} [MonObj B] (M N : RightModules B) :
    Module.finrank ℂ (M ⟶ N) ≤ Module.finrank ℂ (M.A ⟶ N.A) :=
  LinearMap.finrank_le_finrank_of_injective (f := (rightModuleMonad B).forget.mapLinearMap ℂ)
    (rightModuleMonad B).forget.map_injective

theorem module_end_eq_iff {B : C} [MonObj B] (M : RightModules B) :
    Module.finrank ℂ (M ⟶ M) = Module.finrank ℂ (M.A ⟶ M.A) ↔
    ∀ z : M.A ⟶ M.A, z ▷ B ≫ M.a = M.a ≫ z := by
  let F := (rightModuleMonad B).forget
  let l : (M ⟶ M) →ₗ[ℂ] (M.A ⟶ M.A) := F.mapLinearMap ℂ
  have inj : Function.Injective l := F.map_injective
  let : FiniteDimensional ℂ (M ⟶ M) := FiniteDimensional.of_injective l inj
  constructor
  · intro eq z
    have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := l) eq).mp inj
    obtain ⟨f,rfl⟩ := surj z
    exact f.h
  · intro h
    have surj : Function.Surjective l := fun z => ⟨⟨z, h z⟩,rfl⟩
    exact (LinearEquiv.ofBijective l ⟨inj,surj⟩).finrank_eq

section
variable {R J : C} [MonObj R] [MonObj ((𝟙_ C) ⊞ J)]
    (j : J ⟶ R) [IsMonHom (biprod.desc η[R] j)]

local notation "T" => (𝟙_ C) ⊞ J
local notation "i" => biprod.desc η[R] j
local notation "F" => restrictScalars (i)

/-- To lift all endomorphisms, it suffices to intertwine the action of the
second summand. The first summand acts by the unitor. -/
theorem restricted_end_eq (M : RightModules R)
    (h : ∀ z : M.A ⟶ M.A, z ▷ J ≫ M.A ◁ j ≫ M.a = (M.A ◁ j ≫ M.a) ≫ z) :
    Module.finrank ℂ ((F).obj M ⟶ (F).obj M) = Module.finrank ℂ (M.A ⟶ M.A) := by
  apply (module_end_eq_iff _).mpr
  change ∀ z : M.A ⟶ M.A, z ▷ (T) ≫ M.A ◁ i ≫ M.a = (M.A ◁ i ≫ M.a) ≫ z
  intro z
  apply map_biprod_ext (tensorLeft M.A)
  · change M.A ◁ biprod.inl ≫ _ = M.A ◁ biprod.inl ≫ _
    have unit : M.A ◁ η[R] ≫ M.a = (ρ_ M.A).hom := M.action.unit
    rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, biprod.inl_desc,
      Category.assoc (M.A ◁ i), ← whiskerLeft_comp_assoc, biprod.inl_desc, unit,
      ← Category.assoc, unit, rightUnitor_naturality]
  · change M.A ◁ biprod.inr ≫ _ = M.A ◁ biprod.inr ≫ _
    rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, biprod.inr_desc,
      Category.assoc (M.A ◁ i), ← whiskerLeft_comp_assoc, biprod.inr_desc, ← Category.assoc (M.A ◁ j)]
    exact h z

/-- Projection onto the unit is not linear for the restricted action on
the regular module. Thus the vacuum loses an endomorphism. -/
theorem restricted_regular_lt (hR : IsConnectedEtaleAlgebraObject ℂ R)
    [Simple J] (hne : ¬ Nonempty (J ≅ 𝟙_ C)) (hj : j ≠ 0) :
    Module.finrank ℂ ((F).obj (regular R) ⟶ (F).obj (regular R)) <
      Module.finrank ℂ (R ⟶ R) := by
  apply lt_of_le_of_ne (module_hom_le _ _)
  intro eq
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  obtain ⟨p,hp⟩ := Frobenius.FiberPairing.exists_retraction ℂ hR
  have h0 : j ≫ p = 0 := by
    by_contra h
    let := isIso_of_hom_simple h
    exact hne ⟨asIso (j ≫ p)⟩
  let z := p ≫ η[R]
  have hz : η[R] ≫ z = η[R] := by rw [← Category.assoc, hp, Category.id_comp]
  have jz : j ≫ z = 0 := by rw [← Category.assoc, h0, zero_comp]
  have comm : z ▷ (T) ≫ R ◁ i ≫ μ[R] = (R ◁ i ≫ μ[R]) ≫ z :=
    (module_end_eq_iff ((F).obj (regular R))).mp eq z
  have t := (η[R] ⊗ₘ (biprod.inr : J ⟶ (T))) ≫= comm
  rw [tensorHom_comp_whiskerRight_assoc, hz, tensorHom_comp_whiskerLeft_assoc,
    biprod.inr_desc, MonObj.one_mul_hom, Category.assoc (R ◁ i),
    tensorHom_comp_whiskerLeft_assoc, biprod.inr_desc, MonObj.one_mul_hom_assoc, jz, comp_zero] at t
  exact hj ((cancel_epi (λ_ J).hom).mp (by rw [t,comp_zero]))

end
end CatLib.ModularHeight
