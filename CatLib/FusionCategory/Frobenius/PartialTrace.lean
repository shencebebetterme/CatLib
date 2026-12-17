/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:34:35 +08:00
-/
module

public import CatLib.FusionCategory.Center.FormalCodegreeTransfer
public import CatLib.FusionCategory.Dimension.NormalizedTrace
public import CatLib.TensorCategory.Module.Basic

/-! # Partial traces of actions

The sliding calculation of Lemma 8.1 and the scalar test of §8.2 of
Hexagon 2612.01644v2 use only a pivot. No norm estimate is needed
to identify the two closed morphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section Rigid
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : PivotalStructure C) {X Y P B : C}

/-- Close the `B` input and output of `L : X ⊗ B ⟶ B` using the pivotal cap. -/
def actionPartialTrace (L : X ⊗ B ⟶ B) : X ⟶ 𝟙_ C :=
  closeStrand (η_ B (Bᘁ)) (pivotalCap p B) L

/-- Replace the usual cup by a map `t : Y ⟶ B ⊗ Bᘁ`, retaining its input. -/
def actionClosure (L : X ⊗ B ⟶ B) (t : Y ⟶ B ⊗ (Bᘁ : C)) : X ⊗ Y ⟶ 𝟙_ C :=
  X ◁ t ≫ (α_ X B (Bᘁ : C)).inv ≫ L ▷ (Bᘁ : C) ≫ pivotalCap p B

/-- The pivotal cap is dinatural in the strand being closed. -/
theorem pivotalCap_dinatural (q : P ⟶ B) :
    P ◁ qᘁ ≫ pivotalCap p P = q ▷ (Bᘁ : C) ≫ pivotalCap p B := by
  have hn : q ≫ p.iso.hom.app B = p.iso.hom.app P ≫ (qᘁ)ᘁ := p.iso.hom.naturality q
  unfold pivotalCap
  rw [← comp_whiskerRight_assoc q, hn, comp_whiskerRight, Category.assoc,
    rightAdjointMate_comp_evaluation]
  exact whisker_exchange_assoc _ _ _

/-- Slide the mate of `q` around the cap to the output of `M`. -/
theorem actionClosure_slide (M : X ⊗ P ⟶ P) (q : P ⟶ B) (t₀ : Y ⟶ P ⊗ (Bᘁ : C)) :
    actionClosure p M (t₀ ≫ P ◁ qᘁ) =
      X ◁ t₀ ≫ (α_ X P (Bᘁ : C)).inv ≫ (M ≫ q) ▷ (Bᘁ : C) ≫ pivotalCap p B := by
  rw [actionClosure, whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc M,
    pivotalCap_dinatural, comp_whiskerRight, Category.assoc]

/-- Lemma 8.1, the categorical identity. If `q` intertwines the two actions
and `t₀` lifts the cup times `a`, the resulting closure is `ptr(L) ⊗ a`,
with the output unitors displayed explicitly. -/
theorem actionPartialTrace_slide (L : X ⊗ B ⟶ B) (M : X ⊗ P ⟶ P) (q : P ⟶ B)
    (t₀ : Y ⟶ P ⊗ (Bᘁ : C)) (a : Y ⟶ 𝟙_ C)
    (hM : M ≫ q = X ◁ q ≫ L)
    (ht : t₀ ≫ q ▷ (Bᘁ : C) = a ≫ η_ B (Bᘁ)) :
    actionClosure p M (t₀ ≫ P ◁ qᘁ) =
      (actionPartialTrace p L ⊗ₘ a) ≫ (ρ_ (𝟙_ C)).hom := by
  rw [actionClosure_slide, hM, comp_whiskerRight, Category.assoc,
    ← associator_inv_naturality_middle_assoc, ← Category.assoc, ← whiskerLeft_comp, ht,
    tensorHom_def', Category.assoc, rightUnitor_naturality]
  dsimp only [actionPartialTrace, closeStrand]
  monoidal

/-- Testing against a column `x` gives the ordinary pivotal trace of the
endomorphism induced by `x` on the object being closed. -/
theorem actionPartialTrace_test (L : X ⊗ B ⟶ B) (x : 𝟙_ C ⟶ X) :
    x ≫ actionPartialTrace p L =
      (leftQuantumTrace (((λ_ B).inv ≫ x ▷ B ≫ L) ≫ p.iso.hom.app B)).asHom := by
  rw [actionPartialTrace, ← closeStrand_precomp]
  change _ = (leftQuantumTrace (((λ_ B).inv ≫ x ▷ B ≫ L) ≫ (p.iso.app B).hom)).asHom
  rw [leftQuantumTrace_eq_closure]
  dsimp only [closeStrand, pivotalCap, bidualCap, Iso.app_hom]
  monoidal

end Rigid

section Fusion
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (p : PivotalStructure C) {X B : C}

/-- An action by scalar `c` on a test column contributes `c * d(B)`.
The object `B` need not be simple. -/
theorem actionPartialTrace_scalar (L : X ⊗ B ⟶ B) (x : 𝟙_ C ⟶ X) (c : k)
    (hx : (λ_ B).inv ≫ x ▷ B ≫ L = c • 𝟙 B) :
    x ≫ actionPartialTrace p L = (c * pivotalDimension k p B) • 𝟙 (𝟙_ C) := by
  rw [actionPartialTrace_test, quantumDimension_asHom k, hx, Linear.smul_comp, Category.id_comp]
  change quantumDimensionLinear k B (c • p.iso.hom.app B) • 𝟙 _ = _
  rw [map_smul]
  rfl

end Fusion

section Representability
open MonoidalLeftAction
open scoped MonoidalLeftAction
universe v
variable {C M : Type*} [Category.{v} C] [Category.{v} M]

section
variable [MonoidalCategory C] [MonoidalLeftAction C M] {m : M} {X B : C}

/-- For the representing object `B = [m,m]`, specifying a morphism
`ℓ : (X ⊗ B) ⊙ₗ m ⟶ m` defines a unique action `X ⊗ B ⟶ B`. -/
def representedAction (h : ModuleInternalHom C m m B) (ℓ : (X ⊗ B) ⊙ₗ m ⟶ m) :
    X ⊗ B ⟶ B := h.homEquiv.symm ℓ

/-- Evaluation of the represented action recovers the defining morphism. -/
theorem representedAction_eval (h : ModuleInternalHom C m m B) (ℓ : (X ⊗ B) ⊙ₗ m ⟶ m) :
    representedAction h ℓ ⊵ₗ m ≫ h.eval = ℓ :=
  (h.homEquiv_eq _).symm.trans (h.homEquiv.apply_symm_apply ℓ)

end

variable (k : Type*) [Field k] [FusionCategory k C] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] {m : M} {X B : C} (p : PivotalStructure C)

/-- The scalar calculation in §8.2 can be made after evaluation at `m`.
Representability then forces the action on the test column itself to
be scalar, even if the representing object is not simple. -/
theorem actionPartialTrace_represented [(actionRight C m).Linear k]
    (h : ModuleInternalHom C m m B) (ℓ : (X ⊗ B) ⊙ₗ m ⟶ m)
    (x : 𝟙_ C ⟶ X) (c : k)
    (hx : ((λ_ B).inv ≫ x ▷ B) ⊵ₗ m ≫ ℓ = c • h.eval) :
    x ≫ actionPartialTrace p (representedAction h ℓ) = (c * pivotalDimension k p B) • 𝟙 (𝟙_ C) := by
  apply actionPartialTrace_scalar
  apply h.homEquiv.injective
  rw [h.homEquiv_eq _, h.homEquiv_eq (c • 𝟙 B)]
  change ((λ_ B).inv ≫ x ▷ B ≫ representedAction h ℓ) ⊵ₗ m ≫ h.eval =
    (actionRight C m).map (c • 𝟙 B) ≫ h.eval
  rw [← Category.assoc, comp_actionHomLeft, Category.assoc,
    representedAction_eval, hx]
  rw [Functor.map_smul, (actionRight C m).map_id, Linear.smul_comp, Category.id_comp]

end Representability
end CatLib.Frobenius
