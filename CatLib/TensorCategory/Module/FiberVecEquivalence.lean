/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:48:52 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiberVec
public import CatLib.TensorCategory.Module.LineatorTransport
public import CatLib.Models.FiniteVectorSpaces.LinearEquivalence

/-! # Module equivalence of the vector spaces of two fiber functors

The linear autoequivalence underlying any module equivalence is isomorphic
to the identity. Its transported lineator is a monoidal isomorphism between
the two actions as functors to endofunctors. Evaluation at the line recovers
the original fiber functors by full faithfulness of the regular action.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFiberFunctor

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] (P Q : FiniteFiberFunctor k C)

namespace Vec

/-- The identity on the underlying vector spaces, with no action comparison yet. -/
def relabel : Vec P ⥤ Vec Q := 𝟭 (FGModuleCat.{u} k)

instance relabel_linear : (relabel P Q).Linear k :=
  inferInstanceAs ((𝟭 (FGModuleCat.{u} k)).Linear k)

instance relabel_equivalence : (relabel P Q).IsEquivalence :=
  inferInstanceAs (𝟭 (FGModuleCat.{u} k)).IsEquivalence

/-- The only linear equivalence of these two underlying categories, up to natural isomorphism. -/
theorem isoRelabel (E : Vec P ⥤ Vec Q) [E.IsEquivalence] [E.Linear k] :
    Nonempty (E ≅ relabel P Q) := by
  let F := (equivalence P).inverse ⋙ E ⋙ (equivalence Q).functor
  exact FiniteVectorSpaces.linearEquivalenceIsoId k F

local notation "I" => relabel P Q
local notation "L" => curriedActionMop (FGModuleCat k) (FGModuleCat k)

section
variable [(relabel P Q).LeftLinear C]

/-- On the identity functor the oplax lineator compares the actions, objectwise. -/
def lineatorIso : P.F ⋙ L ≅ Q.F ⋙ L :=
  NatIso.ofComponents (fun X =>
    (NatIso.ofComponents (fun m => (μₗIso (I) X m).symm)
      (fun f => δₗ_naturality_right (I) X f)).mop) (by
    intro X Y f
    apply Quiver.Hom.unmop_inj
    apply NatTrans.ext
    funext m
    exact δₗ_naturality_left (I) f m)

theorem lineatorIso_monoidal : (lineatorIso P Q).hom.IsMonoidal where
  unit := by
    apply Quiver.Hom.unmop_inj
    apply NatTrans.ext
    funext m
    exact (δₗ_unitality_inv (I) (C := C) m).symm
  tensor X Y := by
    apply Quiver.Hom.unmop_inj
    apply NatTrans.ext
    funext m
    rw [unmop_comp, unmop_comp, NatTrans.comp_app, NatTrans.comp_app,
      unmop_tensorHom, endofunctorMonoidalCategory_tensorMap_app]
    exact (δₗ_associativity_inv (I) X Y m).symm

end

/-- A monoidal comparison between the action functors makes the identity
on vector spaces into a module equivalence. -/
@[instance_reducible] def relabelLinear (i : Q.F ⋙ L ≅ P.F ⋙ L) (hi : i.hom.IsMonoidal) :
    (I).LeftLinear C := by
  let a (X : C) (m : Vec P) : X ⊙ₗ (I).obj m ≅ (I).obj (X ⊙ₗ m) := (i.app X).unmop.app m
  letI : (I).LaxLeftLinear C := {
    μₗ X m := (a X m).hom
    μₗ_naturality_left := by
      intro X Y f m
      exact congrArg (fun t => t.unmop.app m) (i.hom.naturality f)
    μₗ_naturality_right := by
      intro X m n f
      exact (i.app X).unmop.hom.naturality f
    μₗ_unitality := by
      intro m
      have h := congrArg (fun t => t.unmop.app m) hi.unit
      change (λₗ[C] ((I).obj m)).inv ≫ (a (𝟙_ C) m).hom =
        (I).map (λₗ[C] m).inv at h
      simpa only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, (I).map_id,
        Iso.hom_inv_id_assoc, Category.comp_id] using
        ((λₗ[C] ((I).obj m)).hom ≫= h =≫ (I).map (λₗ[C] m).hom).symm
    μₗ_associativity := by
      intro X Y m
      have h := congrArg (fun t => t.unmop.app m) (hi.tensor X Y)
      rw [unmop_comp, unmop_comp, NatTrans.comp_app, NatTrans.comp_app,
        unmop_tensorHom, endofunctorMonoidalCategory_tensorMap_app, Category.assoc,
        ← NatTrans.naturality_assoc] at h
      change (αₗ X Y ((I).obj m)).inv ≫ (a (X ⊗ Y) m).hom =
        X ⊴ₗ (a Y m).hom ≫ (a X (Y ⊙ₗ m)).hom ≫ (I).map (αₗ X Y m).inv at h
      simpa only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, (I).map_id,
        Iso.hom_inv_id_assoc, Category.comp_id] using
        (αₗ X Y ((I).obj m)).hom ≫= h =≫ (I).map (αₗ X Y m).hom }
  letI (X : C) (m : Vec P) : IsIso (μₗ (I) X m) := (a X m).isIso_hom
  exact ModuleInternalHom.leftLinearOfIsIso (I)

end Vec

/-- On vector spaces two fiber functors determine equivalent linear module
categories precisely when they are monoidally naturally isomorphic. -/
theorem vecEquivalence_iff :
    P ≈ Q ↔ ∃ E : ModuleEquivalence C (Vec P) (Vec Q), E.toFunctor.Linear k := by
  let R := curriedActionMop (FGModuleCat.{u} k) (FGModuleCat.{u} k)
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (MonoidallyIsomorphic.symm h).whiskerRight R
    let := Vec.relabelLinear P Q i hi
    exact ⟨{ toFunctor := Vec.relabel P Q }, Vec.relabel_linear P Q⟩
  · rintro ⟨E, hE⟩
    obtain ⟨i⟩ := Vec.isoRelabel P Q E.toFunctor
    let := ModuleFunctor.transportLinear C i
    let : R.Faithful := FiniteVectorSpaces.curriedAction_faithful k
    let : R.Full := FiniteVectorSpaces.curriedAction_full k
    exact MonoidallyIsomorphic.cancel R ⟨Vec.lineatorIso P Q, Vec.lineatorIso_monoidal P Q⟩

end CatLib.FiniteFiberFunctor
