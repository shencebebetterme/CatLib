/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:06:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.SerreCurry

/-! # Coherence of the source and target constraints of the internal Hom -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd.Serre
open CategoryTheory MonoidalCategory MonoidalLeftAction Category ModuleInternalHom
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteTensorCategory k C] [MonoidalLeftAction C M]
    {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))

open FusionCenter
attribute [local instance 2000] RightRigidCategory.rightDual

theorem transpose_comp {T U : C} {m n : M} (g : T ⟶ U) (w : U ⊙ₗ m ⟶ n) :
    g ≫ (actingHomEquiv (h m n) U).symm w = (actingHomEquiv (h m n) T).symm (g ⊵ₗ m ≫ w) := by
  apply (actingHomEquiv (h m n) T).injective
  erw [Functor.RepresentableBy.homEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

theorem source_unit (m n : M) :
    precompose (h _ n) (h _ n) (λₗ[C] m).hom ≫ (source h (𝟙_ C) m n).hom ≫
        H m n ◁ unitRightDual.hom = (ρ_ (H m n)).inv := by
  let T := H m n
  apply (cancel_epi (𝟙 T)).mp
  rw [← assoc,← assoc,source_eq,homEquiv_precompose]
  have e : (αₗ T (𝟙_ C) m).hom ≫ T ⊴ₗ (λₗ[C] m).hom ≫ actingHomEquiv (h m n) T (𝟙 T) =
      (ρ_ T).hom ⊵ₗ m ≫ actingHomEquiv (h m n) T (𝟙 T) := by rw [rightUnitor_actionHom,assoc]
  rw [e,← transpose_comp,Equiv.symm_apply_apply,curry_unit]

theorem source_tensor (X Y : C) (m n : M) :
    precompose (h _ n) (h _ n) (αₗ X Y m).hom ≫ (source h (X ⊗ Y) m n).hom ≫
        H m n ◁ (rightDualTensorIso X Y).hom =
      (source h X (Y ⊙ₗ m) n).hom ≫ (source h Y m n).hom ▷ (Xᘁ) ≫
        (α_ (H m n) (Yᘁ) (Xᘁ)).hom := by
  let T := H (X ⊙ₗ Y ⊙ₗ m) n
  apply (cancel_epi (𝟙 T)).mp
  rw [← assoc,← assoc,source_eq,homEquiv_precompose,← assoc (𝟙 T),source_eq,
    ← assoc (tensorRightHomEquiv _ _ _ _ _),← tensorRightHomEquiv_naturality,
    source_eq,Equiv.apply_symm_apply,← curry_tensor,transpose_comp]
  congr 3
  apply (cancel_epi ((α_ T X Y).hom ⊵ₗ m)).mp
  rw [← assoc _ ((α_ T X Y).inv ⊵ₗ m),← comp_actionHomLeft,Iso.hom_inv_id,
    id_actionHomLeft,id_comp,associator_actionHom_assoc]

theorem transpose_act {m n : M} {T : C} (X : C) (f : T ⊙ₗ m ⟶ n) :
    X ◁ (actingHomEquiv (h m n) T).symm f ≫ (lineator (h m) X n).hom =
      (actingHomEquiv (h m (X ⊙ₗ n)) (X ⊗ T)).symm ((αₗ X T m).hom ≫ X ⊴ₗ f) := by
  let t := (actingHomEquiv (h m n) T).symm f
  have e : t ⊵ₗ m ≫ (h m n).eval = f :=
    ((h m n).homEquiv_eq t).symm.trans ((actingHomEquiv (h m n) T).apply_symm_apply f)
  apply (actingHomEquiv (h m _) _).injective
  rw [Equiv.apply_symm_apply]
  refine ((h m _).homEquiv_eq _).trans ?_
  change (X ◁ t ≫ _) ⊵ₗ m ≫ (h m (X ⊙ₗ n)).eval = _
  simp [lineator_eval,← actionHomRight_comp,e]

theorem source_target (X Y : C) (m n : M) :
    (lineator (h (Y ⊙ₗ m)) X n).hom ≫ (source h Y m (X ⊙ₗ n)).hom =
      X ◁ (source h Y m n).hom ≫ (α_ X (H m n) (Yᘁ)).inv ≫
        (lineator (h m) X n).hom ▷ (Yᘁ) := by
  let T := H (Y ⊙ₗ m) n
  let a := actingHomEquiv (h (Y ⊙ₗ m) n) T (𝟙 T)
  have e : (lineator (h (Y ⊙ₗ m)) X n).hom =
      (actingHomEquiv (h (Y ⊙ₗ m) (X ⊙ₗ n)) (X ⊗ T)).symm
        ((αₗ X T (Y ⊙ₗ m)).hom ≫ X ⊴ₗ a) := by
    simpa only [a,Equiv.symm_apply_apply,whiskerLeft_id,id_comp] using transpose_act h X a
  rw [e,actSource_transpose,← id_comp (source h Y m n).hom,source_eq,
    ← assoc (X ◁ _),← curry_action,← tensorRightHomEquiv_naturality,
    assoc,transpose_act,transpose_comp,actionHomRight_comp,associator_actionHom_assoc]

end CatLib.ActionEnd.Serre
