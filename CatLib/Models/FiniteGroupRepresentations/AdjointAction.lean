/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:00:11 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Dimension

/-! # The kernel of the conjugation representation on a simple object -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory Category Limits
open scoped Classical FiniteGroupRepresentations
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G]
local notation "D" => FDRep k G

/-- An action operator in the underlying category of vector spaces. -/
abbrev operator (X : D) (g : G) : X.V ⟶ X.V := (Action.ρ X g).asHom

theorem op_mul (X : D) (g h : G) :
    operator X (g*h) = operator X h ≫ operator X g := by
  unfold operator
  rw [map_mul]
  rfl

theorem op_one (X : D) : operator X 1 = 𝟙 _ := by
  unfold operator
  rw [map_one]
  rfl

theorem unit_ext {U W : FGModuleCat k} {f g : U ⟶ W}
    (h : ∀ a : 𝟙_ (FGModuleCat k) ⟶ U, a ≫ f = a ≫ g) : f = g := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have e := h (FGModuleCat.ofHom (LinearMap.toSpanSingleton k _ x))
  have t := LinearMap.congr_fun (congrArg (fun i => i.hom.hom) e) (1 : k)
  change f.hom.hom ((1 : k) • x) = g.hom.hom ((1 : k) • x) at t
  simpa only [one_smul] using t

theorem conjugation (X : D) (g : G) :
    operator (X ⊗ Xᘁ) g = 𝟙 _ ↔
      ∀ f : X.V ⟶ X.V, f ≫ operator X g = operator X g ≫ f := by
  let b := tensorRightHomEquiv (𝟙_ (FGModuleCat k)) X.V (X.Vᘁ) X.V
  let c (f : X.V ⟶ X.V) := η_ X.V (X.Vᘁ) ≫ f ▷ X.Vᘁ
  have cup (f : X.V ⟶ X.V) : b ((λ_ X.V).hom ≫ f) = c f := by
    apply b.symm.injective
    rw [Equiv.symm_apply_apply]
    exact (tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight f).symm
  have eq (f : X.V ⟶ X.V) :
      c f ≫ operator (X ⊗ Xᘁ) g = c (operator X g⁻¹ ≫ f ≫ operator X g) := by
    change c f ≫ (operator X g ⊗ₘ operator (Xᘁ) g) = _
    have dual : operator (Xᘁ) g = rightAdjointMate (operator X g⁻¹) := Action.rightDual_ρ X g
    unfold c
    rw [dual,tensorHom_def',assoc,← whisker_exchange_assoc,
      ← assoc,coevaluation_comp_rightAdjointMate]
    simp only [comp_whiskerRight,assoc]
    rfl
  have inv : operator X g ≫ operator X g⁻¹ = 𝟙 _ := by rw [← op_mul,inv_mul_cancel,op_one]
  have inv' : operator X g⁻¹ ≫ operator X g = 𝟙 _ := by rw [← op_mul,mul_inv_cancel,op_one]
  constructor
  · intro h f
    have e := eq f
    erw [h,comp_id,← cup,← cup] at e
    have t := (cancel_epi (λ_ X.V).hom).mp (b.injective e)
    exact ((show operator X g ≫ f = f ≫ operator X g by
      calc
        _ = operator X g ≫ (operator X g⁻¹ ≫ f ≫ operator X g) := congrArg _ t
        _ = _ := by rw [← assoc,inv,id_comp])).symm
  · intro h
    apply unit_ext
    intro a
    obtain ⟨w,rfl⟩ := b.surjective a
    let f := (λ_ X.V).inv ≫ w
    have s : b w = c f := by unfold f; rw [← cup,Iso.hom_inv_id_assoc]
    erw [s,eq,h,← assoc,inv',id_comp,comp_id]


open scoped commutatorElement

theorem op_commutator (X : D) (g h : G) :
    operator X ⁅g,h⁆ = 𝟙 _ ↔ operator X h ≫ operator X g = operator X g ≫ operator X h := by
  rw [← op_mul,← op_mul]
  have : IsIso (operator X (h*g)) := by
    exact ⟨operator X (h*g)⁻¹,by rw [← op_mul,inv_mul_cancel,op_one],
      by rw [← op_mul,mul_inv_cancel,op_one]⟩
  rw [← cancel_epi (operator X (h*g)),← op_mul,comp_id]
  rw [show ⁅g,h⁆ * (h*g) = g*h by rw [commutatorElement_def]; group]

variable [IsAlgClosed k]

theorem simple_adjoint (X : D) [Simple X] (g : G) :
    operator (X ⊗ Xᘁ) g = 𝟙 _ ↔ ∀ h : G, operator X ⁅g,h⁆ = 𝟙 _ := by
  rw [conjugation]
  simp only [op_commutator]
  refine ⟨fun t h => t _,fun t => ?_⟩
  let a : X ⟶ X := ⟨operator X g,t⟩
  obtain ⟨r,e⟩ := endomorphism_simple_eq_smul_id k a
  have u : r • 𝟙 X.V = operator X g := congrArg Action.Hom.hom e
  intro f
  rw [← u,Linear.comp_smul,Linear.smul_comp,comp_id,id_comp]

end CatLib.FiniteGroupRepresentations
