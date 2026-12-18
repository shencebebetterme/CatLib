/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:30:36 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Fusion

/-! # Commutativity and multiplicity one in the module adjoint -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
variable (k : Type*) [Field k] [IsAlgClosed k]

theorem multiplicity_criterion {B : Type*} [Category* B] [FusionCategory k B] (U : B) :
    (∀ x y : End U, x * y = y * x) ↔
      ∀ (S : B) [Simple S], Module.finrank k (S ⟶ U) ≤ 1 := by
  constructor
  · intro h S _
    have comm (f g : U ⟶ U) : f ≫ g = g ≫ f := End.ext_iff.mp (h (End.of g) (End.of f))
    rw [simple_hom_finrank_swap k S U]
    apply finrank_le_one_iff.mpr
    by_cases existsMap : ∃ f : U ⟶ S, f ≠ 0
    · obtain ⟨f,hf⟩ := existsMap
      let := epi_of_nonzero_to_simple hf
      let := (IsMultifusionCategory.semisimple (k := k) U).isSplitEpi f
      let s := section_ f
      have sf : s ≫ f = 𝟙 S := IsSplitEpi.id f
      refine ⟨f,fun g => ?_⟩
      obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id k (s ≫ g)
      have test := (comm (f ≫ s) (g ≫ s)) =≫ f
      have eq : f ≫ s ≫ g = g := by simpa only [assoc,sf,comp_id,id_comp] using test
      refine ⟨c,?_⟩
      rwa [← hc,Linear.comp_smul,comp_id] at eq
    · push Not at existsMap
      exact ⟨0, fun g => ⟨0, by simp [existsMap g]⟩⟩
  · intro h x y
    apply End.ext
    change y.asHom ≫ x.asHom = x.asHom ≫ y.asHom
    apply Semisimple.map_ext_simple (𝟭 B) (IsMultifusionCategory.semisimple (k := k) U)
    intro i f
    obtain ⟨v,hv⟩ := finrank_le_one_iff.mp (h i.rep)
    obtain ⟨c,rfl⟩ := hv f
    obtain ⟨a,ha⟩ := hv (v ≫ x.asHom)
    obtain ⟨b,hb⟩ := hv (v ≫ y.asHom)
    change (c • v) ≫ _ = (c • v) ≫ _
    rw [Linear.smul_comp,Linear.smul_comp,← assoc,← assoc,← hb,← ha,
      Linear.smul_comp, Linear.smul_comp, ← ha, ← hb, smul_comm b a]

omit [IsAlgClosed k] in
theorem extension_comm_iff [CharZero k] {R : Type*} [Ring R] {ι : Type*}
    (b : Module.Basis ι ℤ R) :
    (∀ x y : R, x * y = y * x) ↔
      (∀ x y : k ⊗[ℤ] R, x * y = y * x) := by
  constructor
  · intro h x y
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => rw [add_mul,mul_add,hx,hx']
    | tmul c r =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => rw [add_mul,mul_add,hy,hy']
      | tmul d s => rw [Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_comm c d,h]
  · intro h x y
    have e := h (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y)
    rw [Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul, one_mul] at e
    apply b.repr.injective
    ext i
    have t := congrArg (fun z => (b.baseChange k).repr z i) e
    simpa using t

open DualModuleCategory
universe v
variable [CharZero k] {C M : Type*} [Category.{v} C] [Category.{v} M]
    [FusionCategory k C] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] [Nonempty (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m) (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
local notation "D" => DualModuleCategory C M k


/-- Corollary 5.14. -/
theorem commutative_iff :
    letI := fusion k ss irr
    letI := (fusion k ss irr).rigid
    ∀ _ : PivotalStructure D, (∀ x y : GrothendieckRing D, x * y = y * x) ↔
      ∀ (S : Center C) [Simple S], Module.finrank k (S ⟶ adjoint k C M) ≤ 1 := by
  let := fusion k ss irr
  let := (fusion k ss irr).rigid
  let := FusionCategory.center k C
  let := (FusionCategory.center k C).rigid
  intro p
  let e := dualGrothendieck k ss irr p
  rw [extension_comm_iff k (GrothendieckRing.compositionBasis k), ← multiplicity_criterion k]
  constructor
  · intro h x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, h]
  · intro h x y
    apply e.injective
    rw [map_mul,map_mul,h]

end CatLib.ActionEnd
