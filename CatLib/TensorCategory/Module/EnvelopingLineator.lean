/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:07:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleSandwich

/-! # Comparing lineators across the regular enveloping action

The diagrams for a lineator on exterior pairs are equivalent to the
corresponding diagrams in the regular bimodule. The comparison uses both
the naturality and the associativity of the chosen action isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C] {F : C ⥤ C}

namespace RegularEnvelopingAction
variable {E : Type*} [Category* E] [MonoidalCategory E] {J : C × Cᴹᵒᵖ ⥤ E} [J.Monoidal]
    [MonoidalLeftAction E C] (r : RegularEnvelopingAction J)

@[reassoc] theorem natural_pair {P Q : C × Cᴹᵒᵖ} (f : P ⟶ Q) (m : C) :
    J.map f ⊵ₗ m ≫ (r.iso Q m).hom = (r.iso P m).hom ≫ ((f.1 ▷ m) ⊗ₘ f.2.unmop) := by
  simpa only [actionHom_id, tensorHom_id] using r.natural f (𝟙 m)



section Transfer
variable (a : ∀ (P : C × Cᴹᵒᵖ) (m : C), J.obj P ⊙ₗ F.obj m ≅ F.obj (J.obj P ⊙ₗ m))
    (b : ∀ (P : C × Cᴹᵒᵖ) (m : C), sandwich P (F.obj m) ≅ F.obj (sandwich P m))
    (h : ∀ P m, (a P m).hom ≫ F.map (r.iso P m).hom =
      (r.iso P (F.obj m)).hom ≫ (b P m).hom)

include h in
theorem left_iff {P Q : C × Cᴹᵒᵖ} (f : P ⟶ Q) (m : C) :
    (J.map f ⊵ₗ F.obj m ≫ (a Q m).hom = (a P m).hom ≫ F.map (J.map f ⊵ₗ m)) ↔
    (((f.1 ▷ F.obj m) ⊗ₘ f.2.unmop) ≫ (b Q m).hom =
      (b P m).hom ≫ F.map ((f.1 ▷ m) ⊗ₘ f.2.unmop)) := by
  rw [← cancel_mono (F.map (r.iso Q m).hom), Category.assoc, h, r.natural_pair_assoc,
    Category.assoc, ← F.map_comp, r.natural_pair, F.map_comp, reassoc_of% h, cancel_epi]

include h in
theorem right_iff (P : C × Cᴹᵒᵖ) {m n : C} (g : m ⟶ n) :
    (J.obj P ⊴ₗ F.map g ≫ (a P n).hom = (a P m).hom ≫ F.map (J.obj P ⊴ₗ g)) ↔
    ((P.1 ◁ F.map g) ▷ P.2.unmop ≫ (b P n).hom =
      (b P m).hom ≫ F.map ((P.1 ◁ g) ▷ P.2.unmop)) := by
  rw [← cancel_mono (F.map (r.iso P n).hom), Category.assoc, h, reassoc_of% r.natural_obj,
    Category.assoc, ← F.map_comp, r.natural_obj, F.map_comp, reassoc_of% h, cancel_epi]

include h in
theorem assoc_iff
    (right : ∀ (P : C × Cᴹᵒᵖ) {m n : C} (g : m ⟶ n),
      J.obj P ⊴ₗ F.map g ≫ (a P n).hom = (a P m).hom ≫ F.map (J.obj P ⊴ₗ g))
    (P Q : C × Cᴹᵒᵖ) (m : C) :
    ((μIso J P Q).hom ⊵ₗ F.obj m ≫ (a (P ⊗ Q) m).hom =
      (αₗ (J.obj P) (J.obj Q) (F.obj m)).hom ≫ J.obj P ⊴ₗ (a Q m).hom ≫
        (a P (J.obj Q ⊙ₗ m)).hom ≫ F.map (αₗ (J.obj P) (J.obj Q) m).inv ≫
          F.map ((μIso J P Q).hom ⊵ₗ m)) ↔
    ((b (P ⊗ Q) m).hom ≫ F.map (sandwichAssoc P Q m).hom =
      (sandwichAssoc P Q (F.obj m)).hom ≫ (P.1 ◁ (b Q m).hom) ▷ P.2.unmop ≫
        (b P (sandwich Q m)).hom) := by
  rw [← cancel_mono (F.map ((r.iso (P ⊗ Q) m).hom ≫ (sandwichAssoc P Q m).hom))]
  simp only [Category.assoc]
  rw [← F.map_comp ((μIso J P Q).hom ⊵ₗ m), ← r.assoc,
    F.map_comp (αₗ _ _ _).hom]
  simp only [F.map_comp]
  rw [reassoc_of% h, ← Category.assoc (F.map (αₗ _ _ _).inv),
    ← F.map_comp (αₗ _ _ _).inv, Iso.inv_hom_id, F.map_id, Category.id_comp, ← reassoc_of% right, h,
    ← actionHomRight_comp_assoc, h, actionHomRight_comp, Category.assoc,
    reassoc_of% r.natural_obj, reassoc_of% r.assoc, cancel_epi, cancel_epi]

end Transfer

/-- Restrict a module endofunctor to the pure tensor actions. -/
def restrict (U : ModuleFunctor E C C) : SandwichLineator U.toFunctor :=
  let a := fun P => μₗIso U.toFunctor (J.obj P)
  let b := fun P m => (r.iso P (U.toFunctor.obj m)).symm ≪≫ a P m ≪≫
    U.toFunctor.mapIso (r.iso P m)
  have h : ∀ P m, (a P m).hom ≫ U.toFunctor.map (r.iso P m).hom =
      (r.iso P (U.toFunctor.obj m)).hom ≫ (b P m).hom := by simp [b]
  { iso := b
    left := fun f m => (r.left_iff a b h f m).mp (μₗ_naturality_left _ _ _)
    right := fun P _ _ g => (r.right_iff a b h P g).mp (μₗ_naturality_right _ _ _)
    assoc P Q m := by
      refine (r.assoc_iff a b h (fun P _ _ g => μₗ_naturality_right _ _ g) P Q m).mp ?_
      dsimp only [a, μₗIso]
      rw [μₗ_naturality_left, μₗ_associativity_inv_assoc,
        Iso.hom_inv_id_assoc] }

@[reassoc] theorem restrict_comm (U : ModuleFunctor E C C) (P : C × Cᴹᵒᵖ) (m : C) :
    μₗ U.toFunctor (J.obj P) m ≫ U.toFunctor.map (r.iso P m).hom =
      (r.iso P (U.toFunctor.obj m)).hom ≫ ((r.restrict U).iso P m).hom := by
  simp [restrict, μₗIso]

end RegularEnvelopingAction
end

namespace RegularEnvelopingAction
attribute [local instance] FiniteMultitensorCategory.reverseTensor
universe v u
variable {k : Type*} [Field k]
  {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
  {E : Type*} [Category* E] [Abelian E] [Linear k E] [MonoidalCategory E]
  [MonoidalLeftAction E C]
  (T : DeligneTensorProduct.{v,u} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (r : RegularEnvelopingAction T.tensor.obj) {F : C ⥤ C}
local notation "J" => T.tensor.obj

/-- Convert a lineator on the pure sandwich action to one on exterior pairs. -/
def exterior (b : SandwichLineator F) : ExteriorLineator T F :=
  let a := fun P m => (r.iso P (F.obj m)) ≪≫ b.iso P m ≪≫ F.mapIso (r.iso P m).symm
  have h : ∀ P m, (a P m).hom ≫ F.map (r.iso P m).hom =
      (r.iso P (F.obj m)).hom ≫ (b.iso P m).hom := by simp [a]
  have right : ∀ P {m n : C} (g : m ⟶ n),
      (J).obj P ⊴ₗ F.map g ≫ (a P n).hom = (a P m).hom ≫ F.map ((J).obj P ⊴ₗ g) :=
    fun P _ _ g => (r.right_iff a b.iso h P g).mpr (b.right P g)
  { iso := a
    left := fun f m => (r.left_iff a b.iso h f m).mpr (b.left f m)
    right := right
    assoc := fun P Q m => (r.assoc_iff a b.iso h right P Q m).mpr (b.assoc P Q m) }

variable [LinearModuleCategory E C k] [RigidCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]

/-- Extend the two commuting actions over the Deligne product. -/
def extend (b : SandwichLineator F) (h : rightExactLinear k C C F) : ModuleFunctor E C C :=
  (exterior T r b).moduleFunctor h

/-- Restriction after extension recovers the original simultaneous lineator. -/
theorem restrict_extend (b : SandwichLineator F) (h : rightExactLinear k C C F)
    (P : C × Cᴹᵒᵖ) (m : C) :
    ((r.restrict (extend T r b h)).iso P m).hom = (b.iso P m).hom := by
  apply (cancel_epi (r.iso P (F.obj m)).hom).mp
  refine (r.restrict_comm (extend T r b h) P m).symm.trans ?_
  refine (congrArg (fun f => f ≫ F.map (r.iso P m).hom)
    (ExteriorLineator.μ_pure (exterior T r b) h P m)).trans ?_
  simp [exterior]

end RegularEnvelopingAction
end CatLib.InternalHochschild
