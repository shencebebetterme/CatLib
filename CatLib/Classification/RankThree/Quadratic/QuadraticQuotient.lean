/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankThree.Cubic.CyclotomicTrace
public import CatLib.FusionCategory.Center.CharacterProjector

/-! # Codegree divisibility in the self-dual rank-three spherical cover -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.RankTwo CatLib.CharacterProjector CatLib.SelfDualSphericalization Matrix
open scoped Matrix
namespace CatLib.RankThree
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] forgetMonoidal
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)

include hu in
/-- The character equations for the rank-three presentation give a genuine
character on the Grothendieck ring in any field. -/
theorem character_of_table {F : Type*} [Field F] (P : Parameters)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n)
    (x : Fin 3 → F) (hx : P.CharacterEquations x) :
    ∃ χ : GrothendieckRing C →+* F, ∀ j, χ (GrothendieckRing.of (e j).rep) = x j := by
  apply ModularDimension.character_of_table e x
  · rw [← hu, e.symm_apply_apply, hx.unit]
    exact one_ne_zero
  · intro i j
    rw [ht]
    fin_cases i <;> fin_cases j <;>
      simp [selfDualTable, Fin.sum_univ_three, hx.unit] <;>
      first | simpa [pow_two] using hx.xx | simpa [pow_two] using hx.yy |
        exact hx.xy | simpa [mul_comm] using hx.xy

omit [Fintype (SimpleClass C)] in
private theorem signed_quotient_at_character [Fintype (SimpleClass (Cover sd))]
    (χ : GrothendieckRing (Cover sd) →+* ℂ) {f : ℂ} (hf : f ≠ 0)
    (hc : codegree χ = 2*f) :
    IsIntegral ℤ ((liftDimension sd e ⬝ᵥ liftDimension sd e)/f) := by
  let p := coverPivotal sd
  have dual (i : SimpleClass (Cover sd)) :
      χ (GrothendieckRing.of (i.repᘁ : Cover sd)) = χ (GrothendieckRing.of i.rep) :=
    congrArg χ (GrothendieckRing.of_iso (cover_selfDual sd i.rep).some.symm)
  have nz : codegree χ ≠ 0 := hc ▸ mul_ne_zero (by norm_num) hf
  obtain ⟨Y,eq⟩ := quotient_is_dimension p χ dual (coverPivotal_spherical sd) nz
  have integral := FusionCenter.pivotalDimension_isIntegral ℂ p Y
  rw [← eq, signedGlobalDimension sd e, hc, mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)] at integral
  exact integral

include hu in
/-- The quotient of the signed global dimension by any nonzero unsigned
codegree is an algebraic integer. -/
theorem signed_quotient_of_unsigned_character (P : Parameters)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n)
    (x : Fin 3 → ℂ) (hx : P.CharacterEquations x) (hd : x ⬝ᵥ x ≠ 0) :
    IsIntegral ℤ ((liftDimension sd e ⬝ᵥ liftDimension sd e)/(x ⬝ᵥ x)) := by
  classical
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  obtain ⟨χ,values⟩ := character_of_table e hu P ht x hx
  let F := SphericalCover.forget (SphericalCover.fourthSquare (comparison sd))
  obtain ⟨hl,hc⟩ := forgetExact sd
  let t := comparison sd
  let : Abelian (SphericalCover (SphericalCover.fourthSquare t)) := SphericalCover.coverAbelian t
  have : (SphericalCover.forget (SphericalCover.fourthSquare t)).PreservesMonomorphisms :=
    inferInstanceAs F.PreservesMonomorphisms
  let ρ := ModularDimension.pullCharacter F χ
  let lab : Bool × Fin 3 ≃ SimpleClass (Cover sd) :=
    (Equiv.prodCongr (Equiv.refl Bool) e).trans (simpleClasses sd)
  have row (b : Bool) (j : Fin 3) : ρ (GrothendieckRing.of (lab (b,j)).rep) = x j := by
    have val (X : Cover sd) : ρ (GrothendieckRing.of X) = χ (GrothendieckRing.of X.obj) :=
      GrothendieckRing.lift_of ..
    exact (val _).trans ((congrArg χ (GrothendieckRing.of_iso (F.mapIso
      (SphericalCover.signedRepIso t b (e j))))).trans (values j))
  apply signed_quotient_at_character sd e ρ hd
  rw [codegree, ← Equiv.sum_comp lab, Fintype.sum_prod_type]
  simp [row, dotProduct, ← pow_two, two_mul]

omit [Fintype (SimpleClass C)] in
/-- The signed global dimension is divisible by every Galois conjugate of
itself. This applies the same transfer projector to the conjugate pivotal
character on the cover. -/
theorem signed_quotient_of_signed_conjugate (τ : ℂ ≃+* ℂ) :
    let δ := liftDimension sd e ⬝ᵥ liftDimension sd e
    IsIntegral ℤ (δ/τ δ) := by
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let p := coverPivotal sd
  let ρ := τ.toRingHom.comp (pivotalCharacter p)
  apply signed_quotient_at_character sd e ρ ((_root_.map_ne_zero _).mpr (liftDimension_dot_ne_zero sd e))
  have eq := congrArg τ (signedGlobalDimension sd e)
  simpa [ρ,p,codegree, show τ (2:ℂ) = 2 from map_ofNat τ 2] using eq

end CatLib.RankThree
