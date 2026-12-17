/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 22:11:58 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalHomModuleFunctor
public import CatLib.TensorCategory.Module.InternalRightModules

/-! # Composition of internal Homs

In a left module category, representing internal Homs admit composition in
the order of evaluation. This gives the internal End algebra and its action
on each internal Hom out of the same object (EGNO, §§7.9–7.10).
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
variable {w x y z : M} {W X Y Z U V : C}

private theorem apply_eq {T : C} (h : ModuleInternalHom C x y X) (q : T ⟶ X) :
    h.homEquiv q = q ⊵ₗ x ≫ h.eval := h.homEquiv_eq q

/-- The internal identity `𝟙_C ⟶ [x,x]` corresponds to the action unitor
`λₓ : 𝟙_C ⊙ₗ x ⟶ x` under the representing bijection. -/
def identity (h : ModuleInternalHom C x x X) : 𝟙_ C ⟶ X :=
  h.homEquiv.symm (λₗ[C] x).hom

/-- Internal composition `[y,z] ⊗ [x,y] ⟶ [x,z]` evaluates `[x,y]` on `x` first,
then evaluates `[y,z]` on the resulting `y`. -/
def composition (g : ModuleInternalHom C y z Y) (f : ModuleInternalHom C x y X)
    (h : ModuleInternalHom C x z Z) : Y ⊗ X ⟶ Z :=
  h.homEquiv.symm ((αₗ Y X x).hom ≫ Y ⊴ₗ f.eval ≫ g.eval)

@[reassoc (attr := simp)] theorem identity_eval (h : ModuleInternalHom C x x X) :
    identity h ⊵ₗ x ≫ h.eval = (λₗ[C] x).hom := by
  rw [← apply_eq]
  exact h.homEquiv.apply_symm_apply _

@[reassoc (attr := simp)] theorem composition_eval (g : ModuleInternalHom C y z Y)
    (f : ModuleInternalHom C x y X) (h : ModuleInternalHom C x z Z) :
    composition g f h ⊵ₗ x ≫ h.eval = (αₗ Y X x).hom ≫ Y ⊴ₗ f.eval ≫ g.eval := by
  rw [← apply_eq]
  exact h.homEquiv.apply_symm_apply _

theorem identity_comp (e : ModuleInternalHom C y y Y) (h : ModuleInternalHom C x y X) :
    identity e ▷ X ≫ composition e h h = (λ_ X).hom := by
  apply h.homEquiv.injective
  simp only [apply_eq, comp_actionHomLeft, Category.assoc, composition_eval]
  simp [whiskerRight_actionHomLeft, -actionHomLeft_action, Category.assoc]
  rw [← action_exchange_assoc, identity_eval, actionUnitIso_hom_naturality]

theorem comp_identity (h : ModuleInternalHom C x y Y) (e : ModuleInternalHom C x x X) :
    Y ◁ identity e ≫ composition h e h = (ρ_ Y).hom := by
  apply h.homEquiv.injective
  simp only [apply_eq, comp_actionHomLeft, Category.assoc, composition_eval]
  simp [Category.assoc]
  rw [← actionHomRight_comp_assoc, identity_eval]

/-- Internal composition satisfies `(h ∘ g) ∘ f = h ∘ (g ∘ f)` after reassociating
`([y,z] ⊗ [x,y]) ⊗ [w,x]`, for any choice of the six representing objects. -/
theorem comp_assoc (h : ModuleInternalHom C y z Z) (g : ModuleInternalHom C x y Y)
    (f : ModuleInternalHom C w x X) (hg : ModuleInternalHom C x z U)
    (gf : ModuleInternalHom C w y V) (t : ModuleInternalHom C w z W) :
    composition h g hg ▷ X ≫ composition hg f t =
      (α_ Z Y X).hom ≫ Z ◁ composition g f gf ≫ composition h gf t := by
  apply t.homEquiv.injective
  simp only [apply_eq, comp_actionHomLeft, Category.assoc, composition_eval]
  simp [whiskerRight_actionHomLeft, -actionHomLeft_action, Category.assoc, actionAssociator_hom]
  rw [← action_exchange_assoc, composition_eval, ← actionHomRight_comp_assoc Z _ (eval C gf),
    composition_eval]
  simp [actionHomRight_comp, Category.assoc]

/-- The algebra `E = [x,x]` has internal identity `η : 𝟙_C ⟶ E` and
multiplication `μ : E ⊗ E ⟶ E` given by composition. -/
def endAlgebra (e : ModuleInternalHom C x x X) : Mon C where
  X := X
  mon := {
    one := identity e
    mul := composition e e e
    one_mul := identity_comp e e
    mul_one := comp_identity e e
    mul_assoc := comp_assoc e e e e e e }

/-- Precomposition `[x,y] ⊗ [x,x] ⟶ [x,y]` makes `[x,y]` a right module over `[x,x]`. -/
def homModule (e : ModuleInternalHom C x x X) (h : ModuleInternalHom C x y Y) :
    RightModules (endAlgebra e).X :=
  RightModules.ofAction {
    act := composition h e h
    unit := comp_identity h e
    assoc := by
      change Y ◁ composition e e e ≫ composition h e h =
        (α_ Y X X).inv ≫ composition h e h ▷ X ≫ composition h e h
      rw [← cancel_epi (α_ Y X X).hom, Iso.hom_inv_id_assoc]
      exact (comp_assoc h e e h e h).symm }

end CatLib.ModuleInternalHom
