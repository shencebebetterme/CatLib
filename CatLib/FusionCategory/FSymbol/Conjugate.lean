/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:01:14 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Realization
public import CatLib.FusionCategory.Dimension.GaloisConjugate

/-!
# Scalar conjugation of trivalent bases

The underlying vertices are unchanged by a field automorphism. Reading
the scalar at a simple endomorphism in the new linear structure applies
the automorphism, so every associator entry is conjugated.
-/

@[expose] public section
noncomputable section
namespace FSymbol.Realization
open CategoryTheory MonoidalCategory CatLib
set_option backward.isDefEq.respectTransparency false

variable {k S : Type*} [Field k] [Fintype S] {N : S → S → S → Prop}
    {C : Type*} [Category* C] [FusionCategory k C] (R : Realization k C N) (σ : k ≃+* k)

def conjugate :
    letI := FusionCategory.conjugate (C:=C) σ
    Realization k C N := by
  refine @Realization.mk k _ C _ _ (FusionCategory.conjugate (C:=C) σ).linear _ S _ N
    R.X R.v R.w (fun s f => σ (R.coeff s f)) R.v_eq_zero R.w_eq_zero R.v_w R.sum_w_v
    R.hom_eq_zero ?_ ?_
  · intro s f
    change f = σ.symm (σ (R.coeff s f)) • 𝟙 _
    rw [σ.symm_apply_apply]
    exact R.eq_coeff_smul s f
  · intro s c
    change σ (R.coeff s (σ.symm c • 𝟙 _)) = c
    rw [R.coeff_smul_id,σ.apply_symm_apply]

theorem conjugate_fSymbol (a b c d x y : S) :
    let v := R.fSymbol a b c d x y
    let Q := R.conjugate σ
    letI := FusionCategory.conjugate (C:=C) σ
    Q.fSymbol a b c d x y = σ v := rfl

variable {R}

theorem IsUnital.conjugate {e : S} {ε : 𝟙_ C ≅ R.X e} (h : R.IsUnital e ε) :
    let Q := R.conjugate σ
    letI := FusionCategory.conjugate (C:=C) σ
    Q.IsUnital e ε :=
  by
    intro Q
    obtain ⟨l,r,a,b⟩ := h
    let := FusionCategory.conjugate (C:=C) σ
    exact ⟨l,r,a,b⟩

theorem Generates.conjugate (h : R.Generates) :
    let Q := R.conjugate σ
    letI := FusionCategory.conjugate (C:=C) σ
    Q.Generates := h

end FSymbol.Realization
