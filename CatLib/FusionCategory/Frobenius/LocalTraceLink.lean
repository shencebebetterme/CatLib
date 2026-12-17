/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:27:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalTraceOrbit
public import CatLib.FusionCategory.Frobenius.ModuleCategory
public import CatLib.TensorCategory.Module.FusionInternalHom

/-! # Internal Homs in the linking category

Burciu–Palcoux 2612.01644v2, Corollary 10.2. The image of [J,K] in
the diagonal block is isomorphic to K ⊗ J*. Comparing simple multiplicities
suffices, so the objectwise action comparison of ModuleLink is enough.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalTrace
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter BlockMorita
open scoped MonoidalLeftAction
attribute [local instance] blockFusion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}

/-- The dual of a simple with left support U has right support U. -/
theorem dual_column {J : A} [Simple J] (hj : IsIso (u.i ▷ J)) :
    column u (Jᘁ : A) := by
  let Y := (Jᘁ : A)
  have h : unitComponent ℂ u (End.of (u.r ≫ u.i)) = 1 := by
    apply smul_left_injective ℂ (id_nonzero U)
    simpa using unitComponent_spec ℂ u (u.r ≫ u.i)
  have e := rightUnitAction_dual_of_row ℂ u hj (u.r ≫ u.i)
  rw [h, one_smul] at e
  refine ⟨⟨Y ◁ u.r, ?_, ?_⟩⟩
  · rw [← whiskerLeft_comp, u.retract, whiskerLeft_id]
  · rw [← whiskerLeft_comp]
    simpa [rightUnitAction, Y] using congrArg (fun f => (ρ_ Y).hom ≫ f ≫ (ρ_ Y).inv) e

variable {C M : Type*} [Category* C] [Category* M] [FusionCategory ℂ C]
    [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    (L : ModuleLink C M u v) [FiniteAbelianCategory ℂ M]

/-- On a linking presentation the base image of the internal Hom [J,K]
is the ambient tensor product KJ*. -/
def internalHomIso [LinearModuleCategory C M ℂ] {J K : M} [Simple J] {H : C}
    (a : ModuleInternalHom C J K H) :
    (L.base.functor.obj H).obj ≅ L.image K ⊗ (L.image J)ᘁ := by
  let := L.image_simple J
  let D : Block u u := ⟨L.image K ⊗ (L.image J)ᘁ,
    tensor_mem_block u u (L.image_block K).1 (dual_column (L.image_block J).1)⟩
  let T := L.base.inverse.obj D
  let F := L.base.functor ⋙ (block u u).ι
  let G := L.objects.functor ⋙ (block u v).ι
  let : L.base.functor.Additive := Functor.additive_of_preserves_binary_products _
  let := L.baseLinear
  let : (actionRight C J).Additive := Functor.additive_of_preserves_binary_products _
  let x := (block u u).ι.mapIso (L.base.counitIso.app D)
  have dim (Z : C) : Module.finrank ℂ (Z ⟶ H) = Module.finrank ℂ (Z ⟶ T) := by
    let e := LinearEquiv.ofBijective (G.mapLinearMap ℂ (X := Z ⊙ₗ J) (Y := K))
      ((Functor.FullyFaithful.ofFullyFaithful G).map_bijective _ _)
    let f := LinearEquiv.ofBijective (F.mapLinearMap ℂ (X := Z) (Y := T))
      ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective _ _)
    let y := (block u v).ι.mapIso (L.action Z J)
    exact (ModuleInternalHom.actingHomLinearEquiv ℂ a Z).finrank_eq.trans
      (e.finrank_eq.trans ((Linear.homCongr ℂ y (Iso.refl (L.image K))).finrank_eq.trans
      ((tensorRightHomLinearEquiv ℂ (F.obj Z) (L.image J) (L.image J)ᘁ (L.image K)).finrank_eq.trans
      ((Linear.homCongr ℂ (Iso.refl (F.obj Z)) x.symm).finrank_eq.trans f.finrank_eq.symm))))
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let μ := fun i : SimpleClass C => Module.finrank ℂ (i.rep ⟶ T)
  let e := (IsMultifusionCategory.semisimple (k := ℂ) H).isoSimpleBiproduct ℂ μ
    (fun i => by rw [dim, finrank_endomorphism_simple_eq_one, mul_one])
  let f := (IsMultifusionCategory.semisimple (k := ℂ) T).isoSimpleBiproduct ℂ μ
    (fun i => by rw [finrank_endomorphism_simple_eq_one, mul_one])
  exact F.mapIso (e ≪≫ f.symm) ≪≫ x

end CatLib.Frobenius.LocalTrace
