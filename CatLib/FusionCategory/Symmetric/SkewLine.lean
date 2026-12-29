/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:08:51 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.OddMultiplicity
public import CatLib.FusionCategory.Symmetric.DeligneConsequences
public import CatLib.Models.FiniteGroupRepresentations.RegularCharacter

/-! # Odd-dimensional simples and alternating line-valued forms

The radical of a line-valued equivariant form is invariant. Irreducibility
and the determinant parity obstruction therefore rule out a skew line
quotient of the tensor square of an odd-dimensional Tannakian simple.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FiniteGroupRepresentations
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

private theorem fdRep_skew_line {G : Type} [Group G] [Finite G]
    {X L : FDRep ℂ G} [Simple X] (dim : Module.finrank ℂ L = 1)
    (odd : Odd (Module.finrank ℂ X)) (f : X ⊗ X ⟶ L)
    (skew : (β_ X X).hom ≫ f = - f) : f = 0 := by
  let e : L ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ (dim.trans (Module.finrank_self _).symm)
  let p : X ⊗[ℂ] X →ₗ[ℂ] L := f.hom.hom.hom
  let B : LinearMap.BilinForm ℂ X := TensorProduct.curry (e.toLinearMap ∘ₗ p)
  have eval (x y : X) : B x y = e (p (x ⊗ₜ[ℂ] y)) := rfl
  have anti (x y : X) : B x y = - B y x := by
    have h : p (x ⊗ₜ[ℂ] y) = - p (y ⊗ₜ[ℂ] x) :=
      congrArg (fun t => t.hom.hom.hom (y ⊗ₜ[ℂ] x)) skew
    rw [eval,eval,h,map_neg]
  have inv (g : G) (x y : X) :
      p (X.ρ g x ⊗ₜ[ℂ] X.ρ g y) = L.ρ g (p (x ⊗ₜ[ℂ] y)) :=
    congrArg (fun t => t.hom.hom (x ⊗ₜ[ℂ] y)) (f.comm g)
  let R : Subrepresentation (X.ρ : Representation ℂ G X) :=
    { toSubmodule := LinearMap.ker B
      apply_mem_toSubmodule := by
        intro g x h
        change B x = 0 at h
        change B (X.ρ g x) = 0
        ext y
        have eq : X.ρ g (X.ρ g⁻¹ y) = y := by
          rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl
        have z : p (x ⊗ₜ[ℂ] X.ρ g⁻¹ y) = 0 := e.injective (by
          rw [← eval,h,map_zero]; rfl)
        rw [eval,← eq,inv,z,map_zero,map_zero]; rfl }
  let := irreducible_of_simple X
  rcases eq_bot_or_eq_top R with h | h
  · exfalso
    apply not_skew_of_odd B _ anti odd
    intro x hx
    have t : x ∈ R := show B x = 0 from LinearMap.ext hx
    rw [h] at t
    exact (Submodule.mem_bot ℂ).mp t
  apply Action.hom_ext
  apply FGModuleCat.hom_ext
  change p = (0 : X ⊗[ℂ] X →ₗ[ℂ] L)
  apply TensorProduct.ext'
  intro x y
  have t : B x = 0 := show x ∈ R by rw [h]; exact trivial
  exact e.injective (by simp only [← eval,t,LinearMap.zero_apply,map_zero])

/-- An alternating map from the square of an odd-dimensional simple
to a line is zero in any complex Tannakian fusion category. -/
theorem IsTannakian.skew_line_eq_zero {C : Type*} [Category* C] [FusionCategory ℂ C]
    [SymmetricCategory C] (tan : IsTannakian ℂ C) {X L : C} [Simple X]
    (line : fusionFPDim ℂ L = 1) {n : ℕ} (dim : fusionFPDim ℂ X = n) (odd : Odd n)
    (f : X ⊗ X ⟶ L) (skew : (β_ X X).hom ≫ f = - f) : f = 0 := by
  obtain ⟨G,grp,finite,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep ℂ C).mp tan
  let : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure ℂ G
  let F := E.equiv.functor
  let := simple_obj F X
  have fp (Y : C) : (Module.finrank ℂ (F.obj Y) : ℝ) = fusionFPDim ℂ Y := by
    rw [← fusionFPDim_eq_finrank]
    exact fusionFPDim_map ℂ F (fun U V => (Functor.Monoidal.μIso F U V).symm)
      (Functor.Monoidal.εIso F).symm _
  have rank : Module.finrank ℂ (F.obj X) = n := by exact_mod_cast (fp X).trans dim
  have one : Module.finrank ℂ (F.obj L) = 1 := by exact_mod_cast (fp L).trans line
  apply F.map_injective
  rw [Functor.map_zero]
  apply (cancel_epi (Functor.LaxMonoidal.μ F X X)).mp
  rw [Limits.comp_zero]
  apply fdRep_skew_line one (rank.symm ▸ odd)
  rw [← Category.assoc,← Functor.Braided.braided X X,Category.assoc,← F.map_comp,
    skew,Functor.map_neg,Preadditive.comp_neg]

end CatLib
