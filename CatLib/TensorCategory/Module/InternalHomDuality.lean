/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionDualAdjunction
public import CatLib.TensorCategory.Module.Basic

/-! # Internal Homs and duality for monoidal actions (§7.9) -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
variable {m n : M} {H : C} (h : ModuleInternalHom C m n H) (X Y : C) [ExactPairing X Y]

/-- For the regular left action, `[m,n] ≅ n ⊗ mᘁ` by the adjunction
`Hom_C(X,n ⊗ mᘁ) ≃ Hom_C(X ⊗ m,n)`, where `mᘁ` is the right dual of `m`. -/
def regular (m n : C) [HasRightDual m] : ModuleInternalHom C m n (n ⊗ mᘁ) :=
  (tensorRightAdjunction m (mᘁ)).representableBy n

/-- Acting on the target gives `[m,X ⊙ₗ n] ≅ X ⊗ [m,n]` by duality (EGNO (7.25)). -/
def actTarget : ModuleInternalHom C m (X ⊙ₗ n) (X ⊗ H) where
  homEquiv {T} := (tensorLeftHomEquiv T X Y H).symm |>.trans h.homEquiv |>.trans
    ((αₗ Y T m).homCongr (Iso.refl n)) |>.trans ((actionDualAdjunction M X Y).homEquiv _ _)
  homEquiv_comp {T T'} f g := by
    let adj := actionDualAdjunction M X Y
    change adj.homEquiv _ _ ((αₗ Y T m).inv ≫ h.homEquiv ((tensorLeftHomEquiv T X Y H).symm (f ≫ g)) ≫ 𝟙 _) =
      f ⊵ₗ m ≫ adj.homEquiv _ _ ((αₗ Y T' m).inv ≫ h.homEquiv ((tensorLeftHomEquiv T' X Y H).symm g) ≫ 𝟙 _)
    rw [tensorLeftHomEquiv_symm_naturality, h.homEquiv_comp, ← adj.homEquiv_naturality_left]
    congr 1
    change (αₗ Y T m).inv ≫ ((Y ◁ f) ⊵ₗ m ≫ _) ≫ _ = Y ⊴ₗ (f ⊵ₗ m) ≫ (αₗ Y T' m).inv ≫ _ ≫ _
    simp

/-- Acting on the source gives `[X ⊙ₗ m,n] ≅ [m,n] ⊗ Y` for an exact pairing
of `X` with its right dual `Y` (EGNO (7.26)). -/
def actSource : ModuleInternalHom C (X ⊙ₗ m) n (H ⊗ Y) where
  homEquiv {T} := (tensorRightHomEquiv T X Y H).symm |>.trans h.homEquiv |>.trans
    ((αₗ T X m).homCongr (Iso.refl n))
  homEquiv_comp {T T'} f g := by
    change (αₗ T X m).inv ≫ h.homEquiv ((tensorRightHomEquiv T X Y H).symm (f ≫ g)) ≫ 𝟙 _ =
      f ⊵ₗ (X ⊙ₗ m) ≫ (αₗ T' X m).inv ≫ h.homEquiv ((tensorRightHomEquiv T' X Y H).symm g) ≫ 𝟙 _
    rw [tensorRightHomEquiv_symm_naturality, h.homEquiv_comp]
    change (αₗ T X m).inv ≫ ((f ▷ X) ⊵ₗ m ≫ _) ≫ _ = _
    simp

/-- Evaluating the representing bijection at the tensor unit gives
`Hom_M(m,X ⊙ₗ n) ≃ Hom_C(𝟙_C,X ⊗ [m,n])` (EGNO (7.24)). -/
def homActEquiv : (m ⟶ X ⊙ₗ n) ≃ (𝟙_ C ⟶ X ⊗ H) :=
  ((λₗ[C] m).symm.homCongr (Iso.refl _)).trans (h.actTarget X Y).homEquiv.symm

/-- For any witness `K` of `[m,X ⊙ₗ n]`, the representing isomorphism is `K ≅ X ⊗ H`
with `H = [m,n]`. -/
def actTargetIso {K : C} (g : ModuleInternalHom C m (X ⊙ₗ n) K) : K ≅ X ⊗ H :=
  g.uniqueUpToIso (h.actTarget X Y)

/-- For any witness `K` of `[X ⊙ₗ m,n]`, the representing isomorphism is `K ≅ H ⊗ Y`
with `H = [m,n]` and `Y` right dual to `X`. -/
def actSourceIso {K : C} (g : ModuleInternalHom C (X ⊙ₗ m) n K) : K ≅ H ⊗ Y :=
  g.uniqueUpToIso (h.actSource X Y)


/-- The evaluation of (7.25) acts on the original evaluation. -/
theorem actTarget_eval :
    (h.actTarget X Y).eval = (αₗ X H m).hom ≫ X ⊴ₗ h.eval := by
  let adj := actionDualAdjunction M X Y
  apply (adj.homEquiv _ _).symm.injective
  change (adj.homEquiv _ _).symm (adj.homEquiv _ _ _) = _
  rw [Equiv.symm_apply_apply]
  change (αₗ Y (X ⊗ H) m).inv ≫ h.homEquiv ((tensorLeftHomEquiv _ X Y H).symm (𝟙 _)) ≫ 𝟙 n =
    (Y ⊴ₗ ((αₗ X H m).hom ≫ X ⊴ₗ h.eval)) ≫ (αₗ Y X n).inv ≫ (ε_ X Y) ⊵ₗ n ≫ (λₗ[C] n).hom
  rw [h.homEquiv_eq]
  change (αₗ Y (X ⊗ H) m).inv ≫ (((tensorLeftHomEquiv _ X Y H).symm (𝟙 _)) ⊵ₗ m ≫ h.eval) ≫ 𝟙 n = _
  simp [-actionHomLeft_action, actionIso_inv, -inv_actionHomLeft, actionAssociator_hom,
    tensorLeftHomEquiv, whiskerRight_actionHomLeft, Category.assoc]
  apply congrArg (fun t => Y ⊴ₗ (αₗ X H m).hom ≫ t)
  simpa [adj, actionDualAdjunction, -actionHomLeft_action, Category.assoc] using (adj.counit.naturality h.eval).symm
end CatLib.ModuleInternalHom
