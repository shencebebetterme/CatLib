/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:06:34 +08:00
-/
module

public import CatLib.TensorCategory.Extension.LiftIsomorphism
public import CatLib.TensorCategory.Equivariantization.BraidedComparison
public import CatLib.TensorCategory.Module.InternalHomModuleFunctor

/-! # Equivariantizations of isomorphic lifts

The multiplication square of an isomorphism of lifts is exactly the
module functor equation for the underlying identity equivalence. Its
lineators are monoidal, so the resulting equivalence preserves the
braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass.Lift
open CategoryTheory MonoidalCategory CategoricalGroupAction MonoidalLeftAction
open Functor.LaxLeftLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

universe u v
variable {k G : Type*} [Field k] [Group G] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [Abelian C] [Linear k C]
    {ρ : G →* BraidedAutEquivClass k C} (L M : Lift ρ)

/-- Keep the two actions separate when they live on the same category. -/
def Space (_L : Lift ρ) := C

instance : Category.{v} L.Space := inferInstanceAs (Category.{v} C)
instance : MonoidalCategory L.Space := inferInstanceAs (MonoidalCategory C)
instance : BraidedCategory L.Space := inferInstanceAs (BraidedCategory C)
instance : Abelian L.Space := inferInstanceAs (Abelian C)
instance : Linear k L.Space := inferInstanceAs (Linear k C)
instance : CategoricalGroupAction G L.Space := L.action
instance : TensorGroupAction k G L.Space := L.tensor
instance : IsBraidedGroupAction G L.Space := L.braided

abbrev Equivariant := EquivariantObject G L.Space

variable {L M}
    (u : M.representatives.Change L.representatives)
    (h : u.Square M.comparisons L.comparisons)

include h in
/-- Multiplication in the form needed by the left module functor. -/
private theorem comparison_mul (g j : G) (X : C) :
    (u.iso (g*j)).hom.app X ≫ (L.comparisons.iso g j).inv.app X =
      (M.comparisons.iso g j).inv.app X ≫
        (M.representatives.F g).map ((u.iso j).hom.app X) ≫
          (u.iso g).hom.app ((L.representatives.F j).obj X) := by
  apply (cancel_epi ((M.comparisons.iso g j).hom.app X)).mp
  erw [← Category.assoc,h g j X,Category.assoc,Category.assoc,Iso.hom_inv_id_app,
    Category.comp_id,Iso.hom_inv_id_app_assoc,(u.iso g).hom.naturality]

private def moduleComparison :
    ModuleEquivalence (Discrete G) L.Space M.Space := by
  let F : L.Space ⥤ M.Space := 𝟭 C
  letI : F.LaxLeftLinear (Discrete G) := {
    μₗ g X := (u.iso g.as).hom.app X
    μₗ_naturality_left := by
      rintro ⟨g⟩ ⟨j⟩ f X
      obtain rfl : g = j := Discrete.eq_of_hom f
      rw [Subsingleton.elim f (𝟙 _),id_actionHomLeft,id_actionHomLeft,
        F.map_id,Category.id_comp,Category.comp_id]
    μₗ_naturality_right g _ _ f := (u.iso g.as).hom.naturality f
    μₗ_associativity g j X := comparison_mul u h g.as j.as X
    μₗ_unitality X := by
      have q := h.unit M.associative L.associative X
      rw [M.comparisons_unitIso,L.comparisons_unitIso] at q
      exact q.symm }
  letI (g : Discrete G) (X : L.Space) : IsIso (μₗ F g X) :=
    inferInstanceAs (IsIso ((u.iso g.as).hom.app X))
  exact { toFunctor := F, linear := ModuleInternalHom.leftLinearOfIsIso F,
          isEquivalence := inferInstanceAs (𝟭 C).IsEquivalence }

/-- Isomorphic lifts have linearly braided equivalent equivariantizations. -/
theorem equivariant_congr (s : M.Isomorphic L) :
    Nonempty (LinearBraidedEquivalence k L.Equivariant M.Equivariant) := by
  obtain ⟨u,h⟩ := s
  let J := moduleComparison u h
  let : J.toFunctor.Braided := (inferInstance : (𝟭 C).Braided)
  let : J.toFunctor.Linear k := (inferInstance : (𝟭 C).Linear k)
  let : J.toFunctor.Additive := (inferInstance : (𝟭 C).Additive)
  refine ⟨EquivariantObject.braidedMapEquivalence J ?_⟩
  intro g
  constructor
  · change (ε (M.representatives.F g) ≫ (M.representatives.F g).map (𝟙 _)) ≫
      (u.iso g).hom.app _ = 𝟙 _ ≫ ε (L.representatives.F g)
    rw [CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp,NatTrans.IsMonoidal.unit]
  · intro X Y
    change (μ (M.representatives.F g) X Y ≫ (M.representatives.F g).map (𝟙 _)) ≫
      (u.iso g).hom.app _ = ((u.iso g).hom.app X ⊗ₘ (u.iso g).hom.app Y) ≫
        𝟙 _ ≫ μ (L.representatives.F g) X Y
    rw [CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp,NatTrans.IsMonoidal.tensor]

end CatLib.BraidedAutEquivClass.Lift
