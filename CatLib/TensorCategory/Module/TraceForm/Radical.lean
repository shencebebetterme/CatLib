/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:44:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.Dimension

/-! # The radical of a symmetric pairing on a simple algebra -/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing
open CategoryTheory Limits MonoidalCategory MonObj Bimodule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable (k : Type*) [Field k] {C : Type*} [Category* C]
  [FusionCategory k C] (p : PivotalStructure C)

section
variable {B : C} [MonObj B] {t : B ⟶ 𝟙_ C} {X : C} {g : X ⟶ B}

theorem radical_right (h : g ≫ toDual t = 0) :
    (g ▷ B ≫ μ[B]) ≫ toDual t = 0 := by
  apply (cancel_mono (λ_ (Bᘁ : C)).inv).mp
  rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation,
    ← tensorRightHomEquiv_whiskerRight_comp_evaluation]
  apply congrArg
  rw [comp_whiskerRight,comp_whiskerRight,Category.assoc,Category.assoc,toDual_evaluation,
    MonObj.mul_assoc_assoc,associator_naturality_left_assoc,← whisker_exchange_assoc,
    ← toDual_evaluation,← comp_whiskerRight_assoc,h]
  simp

theorem radical_left (sym : Symmetric p (toDual t)) (h : g ≫ toDual t = 0) :
    B ◁ g ≫ μ[B] ≫ t = 0 := by
  have e : toDual t ≫ gᘁ = 0 := by
    rw [← show p.iso.hom.app B ≫ (toDual t)ᘁ = toDual t from sym,Category.assoc,
      ← comp_rightAdjointMate,h]
    simp [rightAdjointMate]
  rw [← toDual_evaluation,whisker_exchange_assoc,← rightAdjointMate_comp_evaluation,
    ← comp_whiskerRight_assoc,e]
  simp
end

variable (A : Mon C) [Simple ((toActionModules A A).obj (Bimod.regular A))]

include k in
theorem mono_of_simple {t : A.X ⟶ 𝟙_ C} (sym : Symmetric p (toDual t))
    (ht : t ≠ 0) : Mono (toDual t) := by
  apply Preadditive.mono_of_cancel_zero
  intro X g hg
  let T := rightModuleMonad A.X
  let R := RightModules.regular A.X
  let b : T.free.obj X ⟶ R := T.free.map g ≫ ⟨R.a, R.assoc.symm⟩
  let U := leftActionMonad (RightModules A.X) A.X
  let S := (toActionModules A A).obj (Bimod.regular A)
  let c : U.free.obj (T.free.obj X) ⟶ S := U.free.map b ≫ ⟨S.a, S.assoc.symm⟩
  have z : c.f.f ≫ t = 0 := by
    change ((𝟙 A.X ⊗ₘ b.f) ≫ μ[A.X]) ≫ t = 0
    rw [id_tensorHom,Category.assoc]
    exact radical_left k p sym (radical_right k hg)
  have zc : c = 0 := by
    by_contra n
    let : Epi c := epi_of_nonzero_to_simple n
    have : Epi c.f := U.forget.map_epi c
    have : Epi c.f.f := T.forget.map_epi c.f
    exact ht ((cancel_epi c.f.f).mp (by simpa using z))
  have zb : b = 0 := by
    have hb := congrArg Monad.Algebra.Hom.f zc
    change U.map b ≫ S.a = 0 at hb
    have w := U.η.naturality_assoc b S.a
    change b ≫ U.η.app S.A ≫ S.a = U.η.app _ ≫ U.map b ≫ S.a at w
    rw [hb,comp_zero,show U.η.app S.A ≫ S.a = 𝟙 R from S.unit,Category.comp_id] at w
    exact w
  have hb := congrArg Monad.Algebra.Hom.f zb
  change T.map g ≫ R.a = 0 at hb
  have w := T.η.naturality_assoc g R.a
  change g ≫ T.η.app R.A ≫ R.a = T.η.app X ≫ T.map g ≫ R.a at w
  rw [hb,comp_zero,show T.η.app R.A ≫ R.a = 𝟙 A.X from R.unit,Category.comp_id] at w
  exact w

include k in
theorem nondegenerate_of_dimension (nz : (p.dim A.X).asHom ≠ 0) :
    Nondegenerate p A.X := by
  let f := toDual (regularTrace p A.X)
  let : Mono f := mono_of_simple k p A (trace_symmetric p) fun z =>
    nz (by rw [← trace_unit,z,comp_zero])
  let S := ShortComplex.cokernelSequence f
  have hs := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f)
    (inferInstanceAs (Mono f)) (inferInstanceAs (Epi (cokernel.π f)))
  let : Epi (rightAdjointMate f) := (rightDual_shortExact k S hs).epi_g
  have : Epi f := by
    rw [← show p.iso.hom.app A.X ≫ fᘁ = f from trace_symmetric p]
    exact epi_comp _ (rightAdjointMate f)
  exact isIso_of_mono_of_epi f

end CatLib.FrobeniusPairing
