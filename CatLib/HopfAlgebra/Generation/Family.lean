/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:19:59 +08:00
-/
module

public import CatLib.HopfAlgebra.Generation.FamilyCoefficients
public import CatLib.HopfAlgebra.Cosemisimple

/-! # Generation by a family of finite comodules (EGNO 5.11.9)

The family may be infinite. Each particular comodule only needs a finite
subfamily, possibly with repetitions, because its coefficient space is
finitely generated.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits
open scoped ModuleCat Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace finiteRational

variable {k C A ι : Type*} [Field k] [AddCommGroup C] [Module k C]
    [Ring A] [Algebra k A] (e : A ≃ₗ[k] Module.Dual k C)
local notation "P" => finiteRational e

/-- A finite comodule is a subquotient of a finite sum from a family
exactly when the family spans its matrix coefficients. Repetitions in the
sum are allowed and the indexing type need not be small or nonempty. -/
theorem subquotient_biproduct_iff (X : (P).FullSubcategory) (Y : ι → (P).FullSubcategory) :
    (∃ (n : ℕ) (w : Fin n → ι), IsSubquotientOf X (⨁ fun i => Y (w i))) ↔
    coefficientSpace e X ≤ ⨆ i, coefficientSpace e (Y i) := by
  constructor
  · rintro ⟨n, w, h⟩
    refine (coefficientSpace_subquotient e h).trans ?_
    rw [coefficientSpace_biproduct]
    exact iSup_le fun i => le_iSup (fun j => coefficientSpace e (Y j)) (w i)
  · intro h
    have hc := (Submodule.fg_iff_compact _).mp (coefficientSpace_fg e X)
    obtain ⟨s, hs⟩ := hc.exists_finset_of_le_iSup (fun i => coefficientSpace e (Y i)) h
    let r := Fintype.equivFin s
    let m := Fintype.card s
    let w : Fin m → ι := fun j => (r.symm j).val
    let Z := fun j => Y (w j)
    have hZ : coefficientSpace e X ≤ coefficientSpace e (⨁ Z) := by
      rw [coefficientSpace_biproduct]
      refine hs.trans (iSup_le fun i => iSup_le fun hi => ?_)
      refine le_iSup_of_le (r ⟨i, hi⟩) ?_
      simp only [Z, w, Equiv.symm_apply_apply, le_refl]
    obtain ⟨n, S, i, p, mi, ep⟩ := subquotient_of_coefficients e X (⨁ Z) hZ
    let t := Fintype.equivFin (Σ _ : Fin n, Fin m)
    let v := fun j => w (t.symm j).2
    let q : (⨁ fun _ : Fin n => ⨁ Z) ≅ (⨁ fun j => Y (v j)) :=
      biproductBiproductIso (fun _ : Fin n => Fin m) (fun _ => Z) ≪≫
        biproduct.whiskerEquiv t (fun j => eqToIso (by simp [v, Z]))
    exact ⟨_, v, S, i ≫ q.hom, p, inferInstance, ep⟩

end finiteRational

namespace FiniteRightComodule

open finiteRational
variable {k H ι : Type*} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
local notation "A" => WithConv (H →ₗ[k] k)
local notation "E" => WithConv.linearEquiv k (H →ₗ[k] k)

/-- Every coalgebra element is detected by a finite-dimensional rational
quotient of the convolution dual, so all finite comodules together span `H`. -/
theorem iSup_coefficientSpace_eq_top (k H : Type*) [Field k] [AddCommGroup H] [Module k H]
    [Coalgebra k H] :
    (⨆ X : FiniteRightComodule k H,
      coefficientSpace (WithConv.linearEquiv k (H →ₗ[k] k)) X) = ⊤ := by
  apply iSup_coefficients_of_separates _ (𝟭 (FiniteRightComodule k H))
  intro a ha
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  let I := Coradical.evaluationIdeal k x
  let B := WithConv (H →ₗ[k] k) ⧸ I
  let X : FiniteRightComodule k H :=
    ⟨ModuleCat.of (WithConv (H →ₗ[k] k)) B, Coradical.rational_quotient k x⟩
  have z : Ideal.Quotient.mk I a * 1 = 0 := ha X (1 : B)
  rw [mul_one, Ideal.Quotient.eq_zero_iff_mem] at z
  exact Coradical.eval_zero k z

/-- Generation by finite sums and subquotients is equivalent to spanning
the coalgebra by the matrix coefficients of the given family. -/
theorem subquotients_biproduct_iff_coefficients (Y : ι → FiniteRightComodule k H) :
    (∀ X : FiniteRightComodule k H,
      ∃ (n : ℕ) (w : Fin n → ι), IsSubquotientOf X (⨁ fun i => Y (w i))) ↔
      (⨆ i, coefficientSpace E (Y i)) = ⊤ := by
  simp_rw [subquotient_biproduct_iff E]
  rw [← iSup_le_iff, iSup_coefficientSpace_eq_top k H, top_le_iff]

end FiniteRightComodule

end CatLib
