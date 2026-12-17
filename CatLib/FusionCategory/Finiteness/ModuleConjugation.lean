/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:07:34 +08:00
-/
module

public import CatLib.TensorCategory.Module.LinearActionEnd
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-! # Changing the underlying category of a tensor action

For an equivalence `E : M ≌ N`, conjugation sends an endofunctor `P` to
`E ∘ P ∘ E⁻¹`. Its tensorator cancels the middle `E⁻¹ E`. We use the
composition order `P ⊗ Q = P ∘ Q` appropriate to left actions. The full
subcategory of right-exact linear endofunctors has bilinear tensor product.
See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §7.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinearAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {M N : Type*} [Category* M] [Category* N] (E : M ≌ N)

/-- Conjugation `P ↦ E ∘ P ∘ E⁻¹` on endofunctors in action order. -/
def conjugate : (M ⥤ M)ᴹᵒᵖ ⥤ (N ⥤ N)ᴹᵒᵖ :=
  unmopFunctor _ ⋙ (E.congrLeft).functor ⋙ (E.congrRight).functor ⋙ mopFunctor _

/-- The tensorator of conjugation applies `E P` to the cancellation
`E⁻¹ E Q E⁻¹ ≅ Q E⁻¹`. -/
def conjugateTensor (P Q : (M ⥤ M)ᴹᵒᵖ) :
    (conjugate E).obj P ⊗ (conjugate E).obj Q ≅ (conjugate E).obj (P ⊗ Q) :=
  (mopFunctor _).mapIso
    (Functor.isoWhiskerRight (Functor.isoWhiskerLeft (E.inverse ⋙ Q.unmop)
      E.unitIso.symm) (P.unmop ⋙ E.functor))

instance : (conjugate E).Monoidal := by
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := (mopFunctor _).mapIso E.counitIso.symm
    μIso := conjugateTensor E
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro P Q a R
    apply Quiver.Hom.unmop_inj
    ext n
    change E.functor.map (a.unmop.app _) ≫ E.functor.map (Q.unmop.map _) =
      E.functor.map (P.unmop.map _) ≫ E.functor.map (a.unmop.app _)
    rw [← E.functor.map_comp, ← E.functor.map_comp]
    exact congrArg E.functor.map (a.unmop.naturality _).symm
  · intro Q R P a
    apply Quiver.Hom.unmop_inj
    ext n
    change E.functor.map (P.unmop.map (E.inverse.map (E.functor.map (a.unmop.app _)))) ≫
      E.functor.map (P.unmop.map _) =
      E.functor.map (P.unmop.map _) ≫ E.functor.map (P.unmop.map (a.unmop.app _))
    simp only [← E.functor.map_comp, ← P.unmop.map_comp]
    exact congrArg (fun f => E.functor.map (P.unmop.map f))
      (E.unitIso.inv.naturality (a.unmop.app (E.inverse.obj n)))
  · intro P Q R
    apply Quiver.Hom.unmop_inj
    ext n
    change E.functor.map (P.unmop.map _) ≫ E.functor.map (P.unmop.map (Q.unmop.map _)) ≫
      E.functor.map (𝟙 _) =
      𝟙 _ ≫ E.functor.map (P.unmop.map (E.inverse.map (E.functor.map (Q.unmop.map _)))) ≫
      E.functor.map (P.unmop.map _)
    rw [E.functor.map_id, Category.comp_id, Category.id_comp, ← E.functor.map_comp,
      ← E.functor.map_comp, ← P.unmop.map_comp, ← P.unmop.map_comp]
    exact congrArg (fun f => E.functor.map (P.unmop.map f)) (E.unitIso.inv.naturality _).symm
  · intro P
    apply Quiver.Hom.unmop_inj
    ext n
    change 𝟙 _ = E.counitIso.inv.app (E.functor.obj _) ≫ E.functor.map (E.unitIso.inv.app _) ≫
      E.functor.map (𝟙 _)
    simp
  · intro P
    apply Quiver.Hom.unmop_inj
    ext n
    change 𝟙 _ = E.functor.map (P.unmop.map (E.inverse.map (E.counitIso.inv.app n))) ≫
      E.functor.map (P.unmop.map (E.unitIso.inv.app (E.inverse.obj n))) ≫ E.functor.map (𝟙 _)
    rw [E.functor.map_id, Category.comp_id, ← E.functor.map_comp, ← P.unmop.map_comp]
    simp

section Linear
variable (k : Type*) [Field k] (M) [Abelian M] [Linear k M]

instance : MonoidalPreadditive (endofunctors k M).FullSubcategory where
  whiskerLeft_zero {X Y Z} := by
    apply ObjectProperty.hom_ext
    apply Quiver.Hom.unmop_inj
    ext m
    let : PreservesFiniteColimits X.obj.unmop := X.property.1
    exact X.obj.unmop.map_zero _ _
  zero_whiskerRight := by intros; rfl
  whiskerLeft_add {X Y Z} f g := by
    apply ObjectProperty.hom_ext
    apply Quiver.Hom.unmop_inj
    ext m
    let : PreservesFiniteColimits X.obj.unmop := X.property.1
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts X.obj.unmop
    let := X.obj.unmop.additive_of_preservesBinaryBiproducts
    exact X.obj.unmop.map_add (f := f.hom.unmop.app m) (g := g.hom.unmop.app m)
  add_whiskerRight := by intros; rfl

instance : MonoidalLinear k (endofunctors k M).FullSubcategory where
  whiskerLeft_smul X _ _ r f := by
    apply ObjectProperty.hom_ext
    apply Quiver.Hom.unmop_inj
    ext m
    let : X.obj.unmop.Linear k := X.property.2
    exact X.obj.unmop.map_smul r (f.hom.unmop.app m)
  smul_whiskerRight := by intros; rfl

end Linear
end CatLib.LinearAction
