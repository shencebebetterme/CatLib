/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:41:33 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalAlgebraElements
public import CatLib.TensorCategory.Module.CanonicalAlgebraTrace
public import CatLib.TensorCategory.Module.FusionInternalHom
public import CatLib.TensorCategory.Pivotal.PairMultiplicity
public import CatLib.TensorCategory.Pivotal.SemisimpleTraces
public import CatLib.CategoryTheory.LinearAdjunction

/-! # Diagonal components of the canonical isomorphism (EGNO 7.21.5)

A simple translate of the distinguished module object gives a line of
matrix coefficients. Two complementary lines in the internal end algebra
compute the squared norm, independently of the choice of Frobenius form.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false


open FusionCenter FrobeniusPairing Limits
attribute [local instance 2000] RightRigidCategory.rightDual

variable (k : Type*) [Field k] [IsAlgClosed k] {E M : Type*}
  [Category* E] [FusionCategory k E] [Category* M] [Abelian M] [Linear k M]
  [MonoidalLeftAction E M] [LinearModuleCategory E M k]
  {m n : M} {A B U V X Y Z T : E} (h : ModuleInternalHom E m m A)



/-- The multiplicity of a pair in the end algebra is the dimension of
the Hom space between the corresponding translates. -/
def orbitEquiv (X Y Z : E) [ExactPairing X Y] :
    (Y ⊗ Z ⟶ A) ≃ₗ[k] (Z ⊙ₗ m ⟶ X ⊙ₗ m) := by
  let : (actionRight E m).Additive := Functor.additive_of_preserves_binary_products _
  exact actingHomLinearEquiv k h _ ≪≫ₗ Linear.homCongr k (αₗ Y Z m) (Iso.refl m) ≪≫ₗ
    (LinearAdjunction.homEquiv k (actionDualAdjunction M X Y) _ _).symm

include h in
/-- An orbit isomorphism to a simple object selects a multiplicity-one line. -/
theorem orbit_finrank [Simple n] (Y : E) [ExactPairing X Y]
    (e : X ⊙ₗ m ≅ n) (f : Z ⊙ₗ m ≅ n) :
    Module.finrank k (Y ⊗ Z ⟶ A) = 1 :=
  ((orbitEquiv k h X Y Z ≪≫ₗ Linear.homCongr k f e).finrank_eq).trans
    (finrank_endomorphism_simple_eq_one k n)

variable (φ : RightModules.dualRegular (endAlgebra h).X ≅ RightModules.regular (endAlgebra h).X)

/-- EGNO's map to the double dual is the self-duality followed by the
inverse of its dual. -/
def comparison : A ≅ (doubleDual E).obj A :=
  selfDualLift (regularIso (endAlgebra h).X φ).symm

/-- The counit is nonzero on the unit line. No normalization is imposed. -/
theorem unit_scalar [Simple m] :
    ∃ d : k, d ≠ 0 ∧ identity h ≫ regularCounit (endAlgebra h).X φ = d • 𝟙 (𝟙_ E) := by
  let : (actionRight E m).Additive := Functor.additive_of_preserves_binary_products _
  have dim : Module.finrank k (𝟙_ E ⟶ A) = 1 :=
    ((actingHomLinearEquiv k h (𝟙_ E) ≪≫ₗ
      Linear.homCongr k (λₗ[E] m) (Iso.refl m)).finrank_eq).trans
        (finrank_endomorphism_simple_eq_one k m)
  have hi : identity h ≠ 0 := by
    intro hz
    have eq := identity_eval h
    rw [hz, show (0 : 𝟙_ E ⟶ A) ⊵ₗ m = 0 from (actionRight E m).map_zero _ _,
      zero_comp] at eq
    exact id_nonzero m (by rw [← (λₗ[E] m).inv_hom_id, ← eq, comp_zero])
  have ht : regularCounit (endAlgebra h).X φ ≠ 0 := by
    intro hz
    let := ofRegularIso (endAlgebra h).X φ
    have eq := ComonObj.counit_comul (endAlgebra h).X
    change _ ≫ regularCounit (endAlgebra h).X φ ▷ (endAlgebra h).X = (λ_ (endAlgebra h).X).inv at eq
    rw [hz, MonoidalPreadditive.zero_whiskerRight, comp_zero] at eq
    change 0 = (λ_ A).inv at eq
    apply hi
    rw [← Category.comp_id (identity h), ← (λ_ A).inv_hom_id, ← eq, zero_comp, comp_zero]
  have := FusionCategory.simpleUnit (C := E) k
  have := epi_of_nonzero_to_simple ht
  obtain ⟨d, hd⟩ := endomorphism_simple_eq_smul_id k (identity h ≫ regularCounit (endAlgebra h).X φ)
  refine ⟨d, ?_, hd.symm⟩
  exact fun hz => nonzero_comp_of_multiplicity_one k
    (IsMultifusionCategory.semisimple (k := k) A) dim hi (regularCounit (endAlgebra h).X φ)
    (by rw [← hd, hz, zero_smul])


/-- A simple object's two cup–cap scalars are both nonzero. -/
theorem pairingTrace_ne_zero {X Y : E} [Simple X] (a : ExactPairing X Y)
    (b : ExactPairing Y X) : pairingTrace k b a ≠ 0 := by
  let s := rightDualIso b (HasRightDual.exact (X := Y)) ≪≫
    (dualIso (rightDualIso a (HasRightDual.exact (X := X)))).symm
  have := simple_rightDual k X
  apply right_ne_zero_of_mul (a := pairingTrace k a b)
  have nonzero := mul_ne_zero (simple_quantumDimension_ne_zero k s)
    (simple_quantumDimension_ne_zero k (dualIso s).symm)
  change pairingNorm k a b ≠ 0
  rw [pairingNorm_eq k a b s, squaredNormOfIso_eq]
  exact nonzero

variable [Simple m] [Simple n] [Simple X] [Simple Z]
  [px : ExactPairing X Y] [qx : ExactPairing Y X]
  [pz : ExactPairing Z T] [qz : ExactPairing T Z]
  (e : X ⊙ₗ m ≅ n) (f : Z ⊙ₗ m ≅ n)

include e f px qx pz qz in
/-- The trace of the component on any split inclusion in the coefficient line
is the squared norm of its first orbit object. -/
theorem component (s : X ≅ (doubleDual E).obj X) (i : Y ⊗ Z ⟶ A) (p : A ⟶ Y ⊗ Z)
    (hi : i ≫ p = 𝟙 _) :
    quantumDimension k (i ≫ (comparison k h φ).hom ≫ (doubleDual E).map p) =
      squaredNormOfIso k s := by
  obtain ⟨U, ⟨a⟩⟩ := exists_rep (C := E) k m n
  obtain ⟨V, ⟨b⟩⟩ := exists_rep (C := E) k n m
  obtain ⟨B, ⟨c⟩⟩ := exists_rep (C := E) k n n
  obtain ⟨d, hd, hd'⟩ := unit_scalar k h φ
  let l := coefficient h a b Y e f
  let r := coefficient h a b T f e
  let D := (regularIso (endAlgebra h).X φ).symm
  let cap := D.hom ▷ A ≫ ε_ A (Aᘁ)
  have hcap : cap = composition h h h ≫ regularCounit (endAlgebra h).X φ :=
    regularPairing_eval (endAlgebra h).X φ
  have close {X Y Z T : E} [a₁ : ExactPairing X Y] [a₂ : ExactPairing Y X]
      [ExactPairing Z T] (e : X ⊙ₗ m ≅ n) (f : Z ⊙ₗ m ≅ n) :
      η_ (Y ⊗ Z) (T ⊗ X) ≫
          (coefficient h a b Y e f ⊗ₘ coefficient h a b T f e) ≫ cap =
        (pairingTrace k a₂ a₁ * d) • 𝟙 (𝟙_ E) := by
    rw [hcap, ← Category.assoc, ← Category.assoc, Category.assoc _ _ (composition h h h),
      coefficient_product h a b c e f]
    have cup : η_ Y X ≫ ε_ X Y = pairingTrace k a₂ a₁ • 𝟙 _ := pairingTrace_asHom k a₂ a₁
    rw [cup, Category.assoc, hd', Linear.smul_comp, Category.id_comp, smul_smul]
  have leftClosed := close e f (Y := Y) (T := T)
  have rightClosed := close f e (Y := T) (T := Y)
  change _ ≫ (l ⊗ₘ r) ≫ cap = _ at leftClosed
  change _ ≫ (r ⊗ₘ l) ≫ cap = _ at rightClosed
  have xnz := mul_ne_zero (pairingTrace_ne_zero k px qx) hd
  have ynz := mul_ne_zero (pairingTrace_ne_zero k pz qz) hd
  have := FusionCategory.simpleUnit (C := E) k
  have lnz : l ≠ 0 := by
    intro z
    rw [z, tensorHom_def, MonoidalPreadditive.zero_whiskerRight, zero_comp,
      zero_comp, comp_zero] at leftClosed
    exact (smul_ne_zero xnz (id_nonzero _)) leftClosed.symm
  have rnz : r ≠ 0 := by
    intro z
    rw [z, tensorHom_def, MonoidalPreadditive.zero_whiskerRight, zero_comp,
      zero_comp, comp_zero] at rightClosed
    exact (smul_ne_zero ynz (id_nonzero _)) rightClosed.symm
  obtain ⟨w, hw⟩ := (finrank_eq_one_iff_of_nonzero' l lnz).mp
    (orbit_finrank k h Y e f) i
  have split : l ≫ (w • p) = 𝟙 _ := by rw [Linear.comp_smul, ← Linear.smul_comp, hw, hi]
  have hl := trace_ratio k D (ExactPairing.tensor (X₁ := Y) (X₂ := Z))
    (ExactPairing.tensor (X₁ := T) (X₂ := X)) l (w • p) split r
    (fun g => by
      obtain ⟨v, hv⟩ := (finrank_eq_one_iff_of_nonzero' r rnz).mp
        (orbit_finrank k h T f e) g
      exact ⟨v, hv.symm⟩) ynz leftClosed rightClosed
  rw [Functor.map_smul, Linear.comp_smul, Linear.comp_smul, ← Linear.smul_comp,
    hw, pairingTrace_tensor] at hl
  change quantumDimension k (i ≫ (selfDualLift D).hom ≫ (doubleDual E).map p) = _
  rw [← pairingNorm_eq k px qx s, pairingNorm, hl]
  field_simp [pairingTrace_ne_zero k pz qz, hd]

end CatLib.CanonicalAlgebra
