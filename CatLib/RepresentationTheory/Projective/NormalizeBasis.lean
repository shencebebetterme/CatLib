/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:08:53 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.EndBasis
public import Mathlib.LinearAlgebra.Basis.SMul

/-! # Normalizing a projectively multiplicative basis -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveEndBasis
open CategoryTheory
variable {k G C : Type*} [Field k] [Group G] [Category* C] [Abelian C] [Linear k C]
  {P : C} {α : G → G → kˣ}

theorem cocycle (b : ProjectiveEndBasis P α) (x y z : G) :
    α x y * α (x*y) z = α y z * α x (y*z) := by
  have h := Category.assoc (b.basis z) (b.basis y) (b.basis x)
  rw [b.comp, b.comp x y, Linear.smul_comp, Linear.comp_smul, b.comp, b.comp,
    smul_smul, smul_smul, mul_assoc] at h
  exact Units.ext (smul_left_injective k (b.basis.ne_zero _) h.symm)

theorem normalized (b : ProjectiveEndBasis P α) (x : G) :
    α 1 x = 1 ∧ α x 1 = 1 := by
  have l := b.comp 1 x
  have r := b.comp x 1
  rw [b.one, Category.comp_id, one_mul] at l
  rw [b.one, Category.id_comp, mul_one] at r
  exact ⟨Units.ext (smul_left_injective k (b.basis.ne_zero x) (l.symm.trans (one_smul k _).symm)),
    Units.ext (smul_left_injective k (b.basis.ne_zero x) (r.symm.trans (one_smul k _).symm))⟩

/-- In a group-indexed basis with nonzero structure scalars the degree-one
element is a scalar unit and each other element is automatically invertible. -/
theorem of_basis (b : Module.Basis G k (P ⟶ P))
    (comp : ∀ x y, ∃ u : kˣ, b y ≫ b x = (u : k) • b (x*y)) :
    ∃ β : G → G → kˣ, Nonempty (ProjectiveEndBasis P β) := by
  choose a ha using comp
  let c := a 1 1
  have left (x : G) : b 1 ≫ b x = (c : k) • b x := by
    have e := Category.assoc (b 1) (b 1) (b x)
    have m := ha x 1
    rw [mul_one] at m
    rw [ha 1 1, one_mul, m, Linear.smul_comp, m, Linear.comp_smul, m,
      smul_smul, smul_smul] at e
    exact m.trans (congrArg (· • b x)
      (mul_right_cancel₀ (a x 1).ne_zero (smul_left_injective k (b.ne_zero x) e).symm))
  have all (f : P ⟶ P) : b 1 ≫ f = (c : k) • f := by
    have h : f ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; trivial
    induction h using Submodule.span_induction with
    | mem f h => obtain ⟨x,rfl⟩ := h; exact left x
    | zero => simp
    | add x y _ _ hx hy => rw [Preadditive.comp_add,hx,hy,smul_add]
    | smul r x _ hx => rw [Linear.comp_smul,hx,smul_comm]
  let B := b.unitsSMul fun _ => c⁻¹
  let β (x y : G) := c⁻¹ * a x y
  have eq (x : G) : B x = (↑c⁻¹ : k) • b x := Module.Basis.unitsSMul_apply _
  have one : B 1 = 𝟙 P := by
    have e := all (𝟙 P)
    rw [Category.comp_id] at e
    rw [eq,e,smul_smul,Units.inv_mul,one_smul]
  have law (x y : G) : B y ≫ B x = (β x y : k) • B (x*y) := by
    rw [eq,eq,eq,Linear.smul_comp,Linear.comp_smul,ha,smul_smul,smul_smul,smul_smul]
    simp only [β,Units.val_mul,mul_comm,mul_left_comm]
  refine ⟨β,⟨⟨B,one,law,fun x => ?_⟩⟩⟩
  have l : ((↑(β x x⁻¹)⁻¹ : k) • B x⁻¹) ≫ B x = 𝟙 P := by
    rw [Linear.smul_comp,law,mul_inv_cancel,one,smul_smul,Units.inv_mul,one_smul]
  have r : B x ≫ ((↑(β x⁻¹ x)⁻¹ : k) • B x⁻¹) = 𝟙 P := by
    rw [Linear.comp_smul,law,inv_mul_cancel,one,smul_smul,Units.inv_mul,one_smul]
  have eqInv : (↑(β x x⁻¹)⁻¹ : k) • B x⁻¹ = (↑(β x⁻¹ x)⁻¹ : k) • B x⁻¹ := by
    rw [← Category.comp_id ((↑(β x x⁻¹)⁻¹ : k) • B x⁻¹), ← r, ← Category.assoc,
      l, Category.id_comp]
  exact ⟨_,r,by rw [← eqInv,l]⟩

end CatLib.ProjectiveEndBasis
