/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:29:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.JointLineator

/-! # Descent for the simultaneous lineator of EGNO 7.16.1

Transport the joint lineator to the given action on pure pairs. The
coherence diagrams then extend by the Deligne universal property.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]

local notation "R" => RightExactModuleFunctor C M M k
local notation "D" => DualModuleCategory C M k
local notation "A" => C × DualModuleCategory C M k
local notation "B" => BimoduleFunctor C (RightExactModuleFunctor C M M k) M M

namespace SimultaneousAction
section
variable {F : M ⥤ M}
variable {E : Type*} [Category* E] [MonoidalCategory E] {J : C × DualModuleCategory C M k ⥤ E} [J.Monoidal]
    [MonoidalLeftAction E M] (r : SimultaneousAction J)

@[reassoc] theorem natural_pair {P Q : C × DualModuleCategory C M k} (f : P ⟶ Q) (m : M) :
    J.map f ⊵ₗ m ≫ (r.iso Q m).hom = (r.iso P m).hom ≫ (pairMap f m) := by
  simpa only [actionHom_id, pairMap, carrier] using r.natural f (𝟙 m)

@[reassoc] theorem natural_obj (P : A) {m n : M} (g : m ⟶ n) :
    J.obj P ⊴ₗ g ≫ (r.iso P n).hom = (r.iso P m).hom ≫ (pairFunctor P).map g := by
  have e := r.natural (𝟙 P) g
  rw [J.map_id, id_actionHom] at e
  change _ = (r.iso P m).hom ≫ (carrier P.2).map (𝟙 P.1 ⊙ₗₘ g) ≫ 𝟙 _ at e
  rw [id_actionHom, Category.comp_id] at e
  exact e

section Transfer
variable (a : ∀ (P : C × DualModuleCategory C M k) (m : M), J.obj P ⊙ₗ F.obj m ≅ F.obj (J.obj P ⊙ₗ m))
    (b : ∀ (P : C × DualModuleCategory C M k) (m : M), pairObj P (F.obj m) ≅ F.obj (pairObj P m))
    (h : ∀ P m, (a P m).hom ≫ F.map (r.iso P m).hom =
      (r.iso P (F.obj m)).hom ≫ (b P m).hom)

include h in
theorem left_iff {P Q : C × DualModuleCategory C M k} (f : P ⟶ Q) (m : M) :
    (J.map f ⊵ₗ F.obj m ≫ (a Q m).hom = (a P m).hom ≫ F.map (J.map f ⊵ₗ m)) ↔
    (pairMap f (F.obj m) ≫ (b Q m).hom =
      (b P m).hom ≫ F.map (pairMap f m)) := by
  rw [← cancel_mono (F.map (r.iso Q m).hom), Category.assoc, h, r.natural_pair_assoc,
    Category.assoc, ← F.map_comp, r.natural_pair, F.map_comp, reassoc_of% h, cancel_epi]

include h in
theorem right_iff (P : C × DualModuleCategory C M k) {m n : M} (g : m ⟶ n) :
    (J.obj P ⊴ₗ F.map g ≫ (a P n).hom = (a P m).hom ≫ F.map (J.obj P ⊴ₗ g)) ↔
    ((pairFunctor P).map (F.map g) ≫ (b P n).hom =
      (b P m).hom ≫ F.map ((pairFunctor P).map g)) := by
  rw [← cancel_mono (F.map (r.iso P n).hom), Category.assoc, h, reassoc_of% r.natural_obj,
    Category.assoc, ← F.map_comp, r.natural_obj, F.map_comp, reassoc_of% h, cancel_epi]
  rfl

include h in
theorem assoc_iff
    (right : ∀ (P : C × DualModuleCategory C M k) {m n : M} (g : m ⟶ n),
      J.obj P ⊴ₗ F.map g ≫ (a P n).hom = (a P m).hom ≫ F.map (J.obj P ⊴ₗ g))
    (P Q : C × DualModuleCategory C M k) (m : M) :
    ((μIso J P Q).hom ⊵ₗ F.obj m ≫ (a (P ⊗ Q) m).hom =
      (αₗ (J.obj P) (J.obj Q) (F.obj m)).hom ≫ J.obj P ⊴ₗ (a Q m).hom ≫
        (a P (J.obj Q ⊙ₗ m)).hom ≫ F.map (αₗ (J.obj P) (J.obj Q) m).inv ≫
          F.map ((μIso J P Q).hom ⊵ₗ m)) ↔
    ((b (P ⊗ Q) m).hom ≫ F.map (pairAssoc P Q m).hom =
      (pairAssoc P Q (F.obj m)).hom ≫ (pairFunctor P).map (b Q m).hom ≫
        (b P (pairObj Q m)).hom) := by
  rw [← cancel_mono (F.map ((r.iso (P ⊗ Q) m).hom ≫ (pairAssoc P Q m).hom))]
  simp only [Category.assoc]
  rw [← F.map_comp ((μIso J P Q).hom ⊵ₗ m), ← r.assoc,
    F.map_comp (αₗ _ _ _).hom]
  simp only [F.map_comp]
  rw [reassoc_of% h, ← Category.assoc (F.map (αₗ _ _ _).inv),
    ← F.map_comp (αₗ _ _ _).inv, Iso.inv_hom_id, F.map_id, Category.id_comp, ← reassoc_of% right, h,
    ← actionHomRight_comp_assoc, h, actionHomRight_comp, Category.assoc,
    reassoc_of% r.natural_obj, reassoc_of% r.assoc, cancel_epi, cancel_epi]
  rfl

end Transfer

/-- Restrict a module endofunctor to the pure tensor actions. -/
def restrict (U : ModuleFunctor E M M) : JointLineator (k := k) (C := C) U.toFunctor :=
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

@[reassoc] theorem restrict_comm (U : ModuleFunctor E M M) (P : C × DualModuleCategory C M k) (m : M) :
    μₗ U.toFunctor (J.obj P) m ≫ U.toFunctor.map (r.iso P m).hom =
      (r.iso P (U.toFunctor.obj m)).hom ≫ ((r.restrict U).iso P m).hom := by
  simp [restrict, μₗIso]

end

variable [Abelian (DualModuleCategory C M k)] [Linear k (DualModuleCategory C M k)]
  {E : Type*} [Category* E] [Abelian E] [Linear k E] [MonoidalCategory E]
  [MonoidalLeftAction E M]
  (T : DeligneTensorProduct.{v,u} k C (DualModuleCategory C M k) E) [T.tensor.obj.Monoidal]
  (r : SimultaneousAction T.tensor.obj) {F : M ⥤ M}
local notation "J" => T.tensor.obj

/-- Convert a lineator on the joint action to one on exterior pairs. -/
def exterior (b : JointLineator (k := k) (C := C) F) : ExteriorLineator T F :=
  let a := fun P m => (r.iso P (F.obj m)) ≪≫ b.iso P m ≪≫ F.mapIso (r.iso P m).symm
  have h : ∀ P m, (a P m).hom ≫ F.map (r.iso P m).hom =
      (r.iso P (F.obj m)).hom ≫ (b.iso P m).hom := by simp [a]
  have right : ∀ P {m n : M} (g : m ⟶ n),
      (J).obj P ⊴ₗ F.map g ≫ (a P n).hom = (a P m).hom ≫ F.map ((J).obj P ⊴ₗ g) :=
    fun P _ _ g => (r.right_iff a b.iso h P g).mpr (b.right P g)
  { iso := a
    left := fun f m => (r.left_iff a b.iso h f m).mpr (b.left f m)
    right := right
    assoc := fun P Q m => (r.assoc_iff a b.iso h right P Q m).mpr (b.assoc P Q m) }

variable [LinearModuleCategory E M k] [RigidCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]

/-- Extend the two commuting actions over the Deligne product. -/
def extend (b : JointLineator (k := k) (C := C) F) (h : rightExactLinear k M M F) : ModuleFunctor E M M :=
  (exterior T r b).moduleFunctor h

/-- Restriction after extension recovers the original simultaneous lineator. -/
theorem restrict_extend (b : JointLineator (k := k) (C := C) F) (h : rightExactLinear k M M F)
    (P : C × DualModuleCategory C M k) (m : M) :
    ((r.restrict (extend T r b h)).iso P m).hom = (b.iso P m).hom := by
  apply (cancel_epi (r.iso P (F.obj m)).hom).mp
  refine (r.restrict_comm (extend T r b h) P m).symm.trans ?_
  refine (congrArg (fun f => f ≫ F.map (r.iso P m).hom)
    (ExteriorLineator.μ_pure (exterior T r b) h P m)).trans ?_
  simp [exterior]

end SimultaneousAction
end CatLib.DualModuleCategory
