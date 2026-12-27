/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:20:29 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Inverse
public import CatLib.Models.TambaraYamagami.Pentagon
public import CatLib.TensorCategory.Recoupling.SupportedPentagon

/-! # Recoupling matrices for Tambara–Yamagami data

The normalized symbols of Tambara and Yamagami, *Tensor Categories with
Fusion Rules of Self-Duality for Finite Abelian Groups* (1998), give a
recoupling with inverse coefficients `fSymbol χ⁻¹ τ`.
-/

@[expose] public section

universe z

namespace CatLib.TambaraYamagami

open Label FusionMultiplicity

variable {A k : Type z} [AddCommGroup A] [DecidableEq A] [Field k]
    (χ : A → A → kˣ) (τ : k)

theorem fSymbol_valid (a b c d : Label A) (p q : FusionMultiplicity.Path (Label A) Unit)
    (h : fSymbol χ τ a b c d p.1 q.1 ≠ 0) :
    (rules A).leftValid a b c d p ∧ (rules A).rightValid a b c d q := by
  simpa only [Rules.leftValid, Rules.rightValid, Bool.and_eq_true, rules_allows] using
    fSymbol_support χ τ h

variable [Fintype A] [IsParameterPair χ τ]

/-- The unit channel of `a ⊗ 𝟙 ⊗ b` contributes the identity matrix. -/
theorem fSymbol_triangle (a b d q : Label A) (h : fusion a b d ≠ 0) :
    fSymbol χ τ a (.grp 0) b d a q = if q = b then 1 else 0 := by
  by_cases e : q = b
  · subst q
    cases a <;> cases b <;> cases d <;>
      simp_all [fSymbol, IsSymmetricBicharacter.map_zero_left (χ := χ)]
  · simp [fSymbol, h, e, Ne.symm e]

/-- The standard Tambara–Yamagami associator on a single multiplicity slot.
Its row and column inverses need no choice of complex conjugation on `k`. -/
def recoupling : (rules A).Recoupling k where
  F a b c d p q := fSymbol χ τ a b c d p.1 q.1
  G a b c d p q := fSymbol χ⁻¹ τ a b c d p.1 q.1
  supportF := fSymbol_valid χ τ
  supportG := fSymbol_valid χ⁻¹ τ
  rows a b c d p q := by
    rcases p with ⟨p,⟨⟩,⟨⟩⟩
    rcases q with ⟨q,⟨⟩,⟨⟩⟩
    simpa [FusionMultiplicity.Path, Fintype.sum_prod_type, Rules.leftValid] using
      fSymbol_rows χ τ a b c d p q
  columns a b c d p q := by
    rcases p with ⟨p,⟨⟩,⟨⟩⟩
    rcases q with ⟨q,⟨⟩,⟨⟩⟩
    simpa [FusionMultiplicity.Path, Fintype.sum_prod_type, Rules.rightValid] using
      fSymbol_columns χ τ a b c d p q
  triangle a b d i hi q := by
    rcases q with ⟨q,⟨⟩,⟨⟩⟩
    cases i
    simpa [rules] using fSymbol_triangle χ τ a b d q ((rules_allows _ _ _ _).mp hi)
  pentagon a b c d e x p z t _ _ _ _ _ _ := by
    have h := (pentagon_iff χ τ (fun a => ⟨IsSymmetricBicharacter.map_zero_left a,
      IsSymmetricBicharacter.map_zero_right a⟩)).mpr (inferInstance : IsParameterPair χ τ)
    simpa [FusionMultiplicity.Path, Fintype.sum_prod_type] using
      h.unrestricted (fSymbol_support χ τ) a b c d e x p z t

end CatLib.TambaraYamagami
