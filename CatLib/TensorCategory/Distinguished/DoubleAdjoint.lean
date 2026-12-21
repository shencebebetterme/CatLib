/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:53:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaSecondDual
public import CatLib.TensorCategory.Module.ExactActionProjectives
public import CatLib.TensorCategory.Module.DualRigidity
public import CatLib.TensorCategory.Distinguished.ProjectivePairing
public import CatLib.CategoryTheory.Abelian.ProjectiveYoneda
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import CatLib.CategoryTheory.LinearAdjunction

/-! # Distinguished objects under the double right adjoint

The two projective pairings and the adjunction at the unit identify
the distinguished objects without choosing a pivot.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory Category MonoidalCategory Functor.Monoidal Limits
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
  [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
  {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear k] [F.PreservesMonomorphisms] {I : D ⥤ C} (a : F ⊣ I)

omit [F.Monoidal] [F.Additive] [F.Linear k] in
include k a in
theorem projective_induced (P : D) [Projective P] : Projective (I.obj P) := by
  let := regularLinearModuleCategory k (C := C)
  exact (exactModule_projective_iff_injective k (regularExactModuleAction C) _).mpr
    (a.map_injective P (injective_of_projective P))

/-- The induced map at the unit, before taking linear duals. -/
def unitHom (X : D) : (𝟙_ C ⟶ I.obj X) ≃ₗ[k] (𝟙_ D ⟶ X) :=
  LinearAdjunction.homEquiv k a _ X ≪≫ₗ Linear.homCongr k (εIso F).symm (Iso.refl X)

omit [F.PreservesMonomorphisms] in
theorem unitHom_natural {X Y : D} (f : X ⟶ Y) (x : 𝟙_ C ⟶ I.obj X) :
    unitHom k a Y (x ≫ I.map f) = unitHom k a X x ≫ f := by
  change ((εIso F).hom ≫ (a.homEquiv _ _).symm (x ≫ I.map f)) ≫ 𝟙 _ =
    (((εIso F).hom ≫ (a.homEquiv _ _).symm x) ≫ 𝟙 _) ≫ f
  rw [Adjunction.homEquiv_naturality_right_symm, comp_id, comp_id, Category.assoc]

variable {R : C ⥤ D} (b : I ⊣ R) {U : C} {V : D}
  (c : Radford.Pairing k U) (d : Radford.Pairing k V)

/-- The projective pairing transported down the adjunction tower. -/
def inducedForm (P : D) [Projective P] : (P ⟶ R.obj U) ≃ Module.Dual k (𝟙_ D ⟶ P) :=
  let := projective_induced k a P
  (b.homEquiv P U).symm.trans <| (c.form (I.obj P)).toEquiv.trans
    (unitHom k a P).symm.dualMap.toEquiv

theorem inducedForm_natural {P Q : D} [Projective P] [Projective Q]
    (f : P ⟶ Q) (g : Q ⟶ R.obj U) (x : 𝟙_ D ⟶ P) :
    inducedForm k a b c P (f ≫ g) x = inducedForm k a b c Q g (x ≫ f) := by
  let := projective_induced k a P
  let := projective_induced k a Q
  change c.form _ ((b.homEquiv P U).symm (f ≫ g)) ((unitHom k a P).symm x) =
    c.form _ ((b.homEquiv Q U).symm g) ((unitHom k a Q).symm (x ≫ f))
  rw [Adjunction.homEquiv_naturality_left_symm, c.natural]
  congr 1
  apply (unitHom k a Q).injective
  rw [unitHom_natural, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

include a b c d in
theorem doubleRight_distinguished : Nonempty (R.obj U ≅ V) := by
  let e (P : D) [Projective P] := (inducedForm k a b c P).trans (d.form P).symm.toEquiv
  obtain ⟨i, _⟩ := exists_iso_of_projective_yoneda e (fun P Q _ _ f g => by
    apply (d.form P).injective
    ext x
    change d.form P ((d.form P).symm _) x =
      d.form P (f ≫ (d.form Q).symm _) x
    rw [d.natural, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      inducedForm_natural])
  exact ⟨i⟩

include a c d in
/-- In particular the right adjoint of a perfect tensor functor sends the
distinguished object of its target to a representing source of cointegrals. -/
theorem exists_relative_counit [PreservesFiniteColimits I] :
    ∃ l : I.obj V ⟶ U, ∀ X, Function.Bijective (fun f : X ⟶ V => I.map f ≫ l) := by
  let := a.isRightAdjoint
  let : I.Additive := Functor.additive_of_preserves_binary_products I
  let := ModuleAdjunction.rightAdjoint_kLinear k a
  let := FiniteRightAdjoint.isLeftAdjoint k I
  let t := Adjunction.ofIsLeftAdjoint I
  obtain ⟨e⟩ := doubleRight_distinguished k a t c d
  refine ⟨I.map e.inv ≫ t.counit.app U, fun X => ?_⟩
  let i := (Iso.homCongr (Iso.refl X) e.symm).trans (t.homEquiv X U).symm
  convert i.bijective using 1
  funext f
  change I.map f ≫ I.map e.inv ≫ _ = I.map (𝟙 _ ≫ f ≫ e.inv) ≫ _
  rw [id_comp, I.map_comp, assoc]

end CatLib.TensorFunctor
