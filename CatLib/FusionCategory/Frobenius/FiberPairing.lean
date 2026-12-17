/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:49:02 +08:00
-/
module

public import CatLib.FusionCategory.FrobeniusSeparability
public import CatLib.TensorCategory.Module.FrobeniusCoalgebra
public import CatLib.TensorCategory.Module.RegularModuleHom
public import CatLib.TensorCategory.Module.AlgebraTensor
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The perfect pairing on a connected étale fiber

For Lemma 2.4 of Hexagon 2612.01644v2, choose any retraction of the
algebra unit. The transpose of multiplication followed by this
retraction is invertible. Its inverse copairing spans the centralizing
copairings, and its product is a nonzero scalar multiple of the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FiberPairing
open CategoryTheory MonoidalCategory Limits MonObj FrobeniusPairing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section Monoidal
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]

/-- Equality of the two maps obtained by inserting the tensor into the
left and right regular actions. -/
def Central (z : 𝟙_ C ⟶ A ⊗ A) : Prop :=
  (ρ_ A).inv ≫ A ◁ z ≫ (α_ A A A).inv ≫ μ[A] ▷ A =
    (λ_ A).inv ≫ z ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]

theorem central_of_bimodule {s : A ⟶ A ⊗ A} (hs : IsBimoduleComultiplication s) :
    Central (η[A] ≫ s) := by
  unfold Central
  rw [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.assoc (η[A] ▷ A),
    ← hs.1, ← hs.2, MonObj.mul_one_assoc, MonObj.one_mul_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]

theorem bimodule_eq_of_unit {s d : A ⟶ A ⊗ A}
    (hs : IsBimoduleComultiplication s) (hd : IsBimoduleComultiplication d)
    (eq : η[A] ≫ s = η[A] ≫ d) : s = d := by
  apply (cancel_epi (λ_ A).hom).mp
  rw [← MonObj.one_mul, Category.assoc, hs.2, ← comp_whiskerRight_assoc, eq,
    comp_whiskerRight, Category.assoc, ← hd.2, Category.assoc]

end Monoidal

section Line
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {A : C} [MonObj A] [ExactPairing A A]
    (t : A ⟶ 𝟙_ C) (cap : ε_ A A = μ[A] ≫ t)

/-- The space of copairings commuting with the two outer actions. -/
def centralSpace (A : C) [MonObj A] : Submodule k (𝟙_ C ⟶ A ⊗ A) where
  carrier := {z | Central z}
  zero_mem' := by simp [Central]
  add_mem' := by
    intro a b ha hb
    change Central a at ha
    change Central b at hb
    change Central (a + b)
    simp only [Central, MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add] at *
    rw [ha, hb]
  smul_mem' := by
    intro d a ha
    change Central (d • a)
    change Central a at ha
    simp only [Central, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul] at *
    rw [ha]

omit [ExactPairing A A] in
theorem bimodule_smul (a : k) {s : A ⟶ A ⊗ A} (hs : IsBimoduleComultiplication s) :
    IsBimoduleComultiplication (a • s) := by
  simp only [IsBimoduleComultiplication, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  exact ⟨congrArg (a • ·) hs.1, congrArg (a • ·) hs.2⟩

include cap in
/-- For a centralizing tensor, the associated endomorphism is right
multiplication by the value obtained by evaluating its second leg. -/
theorem central_transpose {z : 𝟙_ C ⟶ A ⊗ A} (hz : Central z) :
    (λ_ A).inv ≫ (tensorRightHomLinearEquiv k (𝟙_ C) A A A).symm z =
      (ρ_ A).inv ≫ A ◁ (z ≫ A ◁ t ≫ (ρ_ A).hom) ≫ μ[A] := by
  unfold Central at hz
  change (λ_ A).inv ≫ z ▷ A ≫ (α_ A A A).hom ≫ A ◁ ε_ A A ≫ (ρ_ A).hom = _
  rw [cap, whiskerLeft_comp, Category.assoc (A ◁ μ[A]), ← reassoc_of% hz,
    ← whisker_exchange_assoc μ[A] t]
  monoidal

include cap in
theorem central_scalar (connected : Module.finrank k (𝟙_ C ⟶ A) = 1)
    (hne : η[A] ≠ 0) {z : 𝟙_ C ⟶ A ⊗ A} (hz : Central z) :
    ∃ a : k, z = a • η_ A A := by
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one connected hne
    (z ≫ A ◁ t ≫ (ρ_ A).hom)
  refine ⟨a, ?_⟩
  apply (tensorRightHomLinearEquiv k (𝟙_ C) A A A).symm.injective
  apply (cancel_epi (λ_ A).inv).mp
  rw [central_transpose k t cap hz, ← ha, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, MonObj.mul_one, Iso.inv_hom_id, map_smul,
    Linear.comp_smul]
  change _ = a • ((λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ ε_ A A ≫ (ρ_ A).hom)
  rw [ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id]

end Line

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {A : C} [MonObj A] (hA : IsConnectedEtaleAlgebraObject k A)
    (t : A ⟶ 𝟙_ C) (ht : η[A] ≫ t = 𝟙 _)
include hA ht

omit ht in
/-- A connected étale algebra always admits a unit retraction. -/
theorem exists_retraction : ∃ e : A ⟶ 𝟙_ C, η[A] ≫ e = 𝟙 _ := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let := projective_of_semisimple (IsMultifusionCategory.semisimple k) (𝟙_ C)
  let := injective_of_projective (𝟙_ C)
  have ne : η[A] ≠ 0 := by
    intro hz
    have h : 𝟙 A = 0 := by
      rw [← (λ_ A).inv_hom_id, ← MonObj.one_mul A, hz]
      simp
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hA.2.symm ▸ Nat.zero_lt_one)
    exact hf ((Category.comp_id f).symm.trans (by rw [h, comp_zero]))
  let := mono_of_nonzero_from_simple ne
  exact ⟨Injective.factorThru (𝟙 _) η[A], Injective.comp_factorThru ..⟩

/-- The fiber pairing is perfect for every retraction of the unit. -/
theorem perfect : IsIso (toDual t) := by
  let := hA.1.1
  let := RightModules.simple_regular_of_finrank_one k A
    (RightModules.semisimple_of_fusion k hA.1.2 _) hA.2
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  exact isIso_of_simple_regular k (fun h ↦ id_nonzero (𝟙_ C) (ht.symm.trans (by rw [h, comp_zero])))

/-- Pull the perfect pairing back to any isomorphic object, in particular
the sum of the degree-one generators on the fiber. -/
theorem perfect_pullback {Q : C} (f : Q ⟶ A) [IsIso f] :
    ∃ i : Q ≅ (Qᘁ : C), i.hom ▷ Q ≫ ε_ Q (Qᘁ) = (f ⊗ₘ f) ≫ μ[A] ≫ t := by
  let := perfect k hA t ht
  refine ⟨(asIso f ≪≫ asIso (toDual t)) ≪≫ dualIso (asIso f), ?_⟩
  change ((f ≫ toDual t) ≫ fᘁ) ▷ Q ≫ ε_ Q (Qᘁ) = _
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, comp_whiskerRight, Category.assoc, toDual_evaluation,
    ← tensorHom_def'_assoc]

/-- Use the inverse transpose to identify the dual with the algebra. -/
@[instance_reducible] def pairing (ht : η[A] ≫ t = 𝟙 _) : ExactPairing A A := by
  let := hA.1.1
  let := perfect k hA t ht
  exact exactPairing t

theorem pairing_cap : (pairing k hA t ht).evaluation' = μ[A] ≫ t :=
  toDual_evaluation t

/-- The inverse copairing of the fiber form. -/
def cup (ht : η[A] ≫ t = 𝟙 _) : 𝟙_ C ⟶ A ⊗ A := (pairing k hA t ht).coevaluation'

/-- The Frobenius coproduct defined by the inverse pairing. -/
def delta (ht : η[A] ≫ t = 𝟙 _) : A ⟶ A ⊗ A :=
  letI := pairing k hA t ht
  comul A

theorem delta_bimodule : IsBimoduleComultiplication (delta k hA t ht) := by
  let := pairing k hA t ht
  exact comul_bimodule t (pairing_cap k hA t ht)

theorem unit_delta : η[A] ≫ delta k hA t ht = cup k hA t ht := by
  let := pairing k hA t ht
  exact unit_comul

theorem cup_central : Central (cup k hA t ht) := by
  rw [← unit_delta]
  exact central_of_bimodule (delta_bimodule k hA t ht)

omit hA [BraidedCategory C] in
theorem unit_ne_zero : η[A] ≠ 0 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  exact fun hz ↦ id_nonzero (𝟙_ C) (ht.symm.trans (by rw [hz, zero_comp]))

theorem cup_ne_zero : cup k hA t ht ≠ 0 := by
  let := pairing k hA t ht
  have eq : cup k hA t ht ≫ A ◁ t = η[A] ≫ (ρ_ A).inv := by
    rw [← unit_delta, Category.assoc]
    exact η[A] ≫= comul_counit t (pairing_cap k hA t ht)
  intro hz
  apply unit_ne_zero k t ht
  apply (cancel_mono (ρ_ A).inv).mp
  rw [← eq, hz, zero_comp, zero_comp]

theorem central_iff (z : 𝟙_ C ⟶ A ⊗ A) :
    Central z ↔ ∃ a : k, z = a • cup k hA t ht := by
  constructor
  · intro hz
    let := pairing k hA t ht
    exact central_scalar k t (pairing_cap k hA t ht) hA.2 (unit_ne_zero k t ht) hz
  · rintro ⟨a, rfl⟩
    exact (centralSpace k A).smul_mem a (cup_central k hA t ht)

/-- The centralizing tensors form a line, with basis the inverse
copairing. This uses only connectedness and the perfect pairing. -/
theorem central_finrank : Module.finrank k (centralSpace k A) = 1 := by
  have eq : centralSpace k A = Submodule.span k {cup k hA t ht} := by
    ext z
    change Central z ↔ _
    rw [central_iff k hA t ht, Submodule.mem_span_singleton]
    exact exists_congr fun _ ↦ eq_comm
  rw [eq, finrank_span_singleton (cup_ne_zero k hA t ht)]

/-- Bimodule maps into the tensor square are determined by that same
line, since they are determined by their value on the unit. -/
theorem bimodule_scalar {s : A ⟶ A ⊗ A} (hs : IsBimoduleComultiplication s) :
    ∃ a : k, s = a • delta k hA t ht := by
  obtain ⟨a, eq⟩ := (central_iff k hA t ht _).mp (central_of_bimodule hs)
  refine ⟨a, bimodule_eq_of_unit hs (bimodule_smul k a (delta_bimodule k hA t ht)) ?_⟩
  rw [Linear.comp_smul, unit_delta, eq]

/-- The existing separability splitting must be a scalar multiple of
the coproduct from this particular choice of retraction. -/
theorem normalized_delta :
    ∃ a : k, IsBimoduleComultiplication (a • delta k hA t ht) ∧
      (a • delta k hA t ht) ≫ μ[A] = 𝟙 A := by
  obtain ⟨s, hs, eq⟩ := hA.1.2
  obtain ⟨a, rfl⟩ := bimodule_scalar k hA t ht hs
  exact ⟨a, hs, eq⟩

theorem cup_mul_ne_zero : cup k hA t ht ≫ μ[A] ≠ 0 := by
  obtain ⟨a, _, eq⟩ := normalized_delta k hA t ht
  have e := η[A] ≫= eq
  rw [← Category.assoc, Linear.comp_smul, unit_delta, Linear.smul_comp, Category.comp_id] at e
  intro hz
  exact unit_ne_zero k t ht (e.symm.trans (by rw [hz, smul_zero]))

/-- Multiplying the inverse copairing gives a nonzero multiple of the unit. -/
theorem cup_mul :
    ∃ a : k, a ≠ 0 ∧ cup k hA t ht ≫ μ[A] = a • η[A] := by
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hA.2 (unit_ne_zero k t ht)
    (cup k hA t ht ≫ μ[A])
  exact ⟨a, fun hz ↦ cup_mul_ne_zero k hA t ht (ha.symm.trans (by rw [hz, zero_smul])), ha.symm⟩

end CatLib.Frobenius.FiberPairing
