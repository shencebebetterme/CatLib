/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:28:21 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.BalancedTensorObject

/-! # Extending a linear action to a right exact functor

Given an endomorphism action on an object in an abelian target, tensor it
with the Hom spaces from a projective object. Right exactness follows from
the tensor presentation. Evaluation on the projective recovers the action.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinearEndAction
open CategoryTheory Limits Preadditive
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D] {P : C} {V : D}
    (ρ : LinearEndAction k P V) [∀ X : C, FiniteDimensional k (P ⟶ X)]

/-- Maps out of a balanced tensor are detected by the universal pairing. -/
theorem hom_ext {X : C} {Y : D} {f g : (ρ.tensor X).obj ⟶ Y}
    (h : ∀ x, (ρ.tensor X).pair x ≫ f = (ρ.tensor X).pair x ≫ g) : f = g := by
  let t := ρ.tensor X
  let b := (rightComp V g).comp t.pair.toAddMonoidHom
  have hb (a : P ⟶ P) (x : P ⟶ X) : b (a ≫ x) = ρ.map a ≫ b x := by
    change t.pair (a ≫ x) ≫ g = _ ≫ t.pair x ≫ g
    rw [t.balance, Category.assoc]
  exact (t.universal b hb).unique h (fun _ => rfl)

theorem exists_map {X Y : C} (f : X ⟶ Y) :
    ∃! g : (ρ.tensor X).obj ⟶ (ρ.tensor Y).obj,
      ∀ x, (ρ.tensor X).pair x ≫ g = (ρ.tensor Y).pair (x ≫ f) := by
  let b := (ρ.tensor Y).pair.toAddMonoidHom.comp (rightComp P f)
  refine (ρ.tensor X).universal b ?_
  intro a x
  change (ρ.tensor Y).pair ((a ≫ x) ≫ f) = ρ.map a ≫ (ρ.tensor Y).pair (x ≫ f)
  rw [Category.assoc, Tensor.balance]

/-- Extension on a morphism by postcomposition in the Hom space. -/
def tensorMap {X Y : C} (f : X ⟶ Y) : (ρ.tensor X).obj ⟶ (ρ.tensor Y).obj :=
  (ρ.exists_map f).choose

@[reassoc] theorem pair_tensorMap {X Y : C} (x : P ⟶ X) (f : X ⟶ Y) :
    (ρ.tensor X).pair x ≫ ρ.tensorMap f = (ρ.tensor Y).pair (x ≫ f) :=
  (ρ.exists_map f).choose_spec.1 x

/-- Tensoring with the coefficient object over the endomorphism algebra. -/
def tensorFunctor : C ⥤ D where
  obj X := (ρ.tensor X).obj
  map f := ρ.tensorMap f
  map_id X := ρ.hom_ext fun x => by rw [pair_tensorMap,Category.comp_id,Category.comp_id]
  map_comp f g := ρ.hom_ext fun x => by
    rw [pair_tensorMap, pair_tensorMap_assoc, pair_tensorMap, Category.assoc]

instance additive : ρ.tensorFunctor.Additive where
  map_add := ρ.hom_ext fun x => by
    dsimp only [tensorFunctor]
    rw [comp_add, pair_tensorMap, pair_tensorMap, pair_tensorMap, comp_add, map_add]

instance linear : ρ.tensorFunctor.Linear k where
  map_smul f r := ρ.hom_ext fun x => by
    dsimp only [tensorFunctor]
    rw [Linear.comp_smul, pair_tensorMap, pair_tensorMap, Linear.comp_smul, map_smul]

/-- The balanced universal property gives an Eilenberg–Watts tensor presentation. -/
def presentation : TensorPresentation P ρ.tensorFunctor where
  V := V
  action := ρ.action
  pair X := (ρ.tensor X).pair.toAddMonoidHom
  balance X := (ρ.tensor X).balance
  naturality x f := (ρ.pair_tensorMap x f).symm
  universal {X _} := (ρ.tensor X).universal

instance preservesFiniteColimits [Projective P] : PreservesFiniteColimits ρ.tensorFunctor :=
  ρ.presentation.rightExact

/-- Evaluation at `P` recovers the coefficient object via the identity of `P`. -/
def coefficientIso : V ≅ ρ.tensorFunctor.obj P := by
  let h := (ρ.tensor P).universal ρ.map.toAddMonoidHom ρ.map_comp
  let g := h.choose
  have hg : ∀ x, (ρ.tensor P).pair x ≫ g = ρ.map x := h.choose_spec.1
  refine ⟨(ρ.tensor P).pair (𝟙 P),g,(hg _).trans ρ.map_id,ρ.hom_ext fun x => ?_⟩
  dsimp only [tensorFunctor]
  rw [← Category.assoc, hg, ← Tensor.balance, Category.comp_id, Category.comp_id]

/-- The comparison intertwines every endomorphism of the chosen projective. -/
theorem coefficientIso_hom_naturality (a : P ⟶ P) :
    ρ.map a ≫ ρ.coefficientIso.hom = ρ.coefficientIso.hom ≫ ρ.tensorFunctor.map a := by
  change ρ.map a ≫ (ρ.tensor P).pair (𝟙 P) = (ρ.tensor P).pair (𝟙 P) ≫ ρ.tensorMap a
  rw [pair_tensorMap, Category.id_comp, ← Tensor.balance, Category.comp_id]

end CatLib.LinearEndAction
