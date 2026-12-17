/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:41:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedFamily
public import CatLib.TensorCategory.Module.RelativeDeligneFunctor
public import CatLib.TensorCategory.Module.OuterContractions
public import CatLib.TensorCategory.Module.BalancedGenerators

/-! # Slicing a triple product on the right

With `B_p(m,n) = S(m,W(n,p))`, a map `p ⟶ p'` induces a balanced
transformation `B_p ⟶ B_p'`. The second balancing of the triple product
is a balanced isomorphism of the slices after restriction along `− · e`.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalRightAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section
variable {D M N R X : Type*} [Category* D] [Category* M] [Category* N] [Category* R] [Category* X]
    [MonoidalCategory D] [MonoidalRightAction D M] [MonoidalLeftAction D N] [MonoidalLeftAction D R]
    {F G : ModuleFunctor D N R} (S : BalancedBifunctor D M R X)

/-- An equivariant transformation in the second variable induces a balanced transformation. -/
def pullLeftMap (a : F ⟶ G) : S.pullLeft F ⟶ S.pullLeft G where
  hom := {
    app i := (S.second i.1).map (a.hom.app i.2)
    naturality := by
      rintro ⟨m,n⟩ ⟨m',n'⟩ f
      change S.toFunctor.map (f.1 ×ₘ F.toFunctor.map f.2) ≫ S.toFunctor.map (𝟙 _ ×ₘ _) =
        S.toFunctor.map (𝟙 _ ×ₘ _) ≫ S.toFunctor.map (f.1 ×ₘ G.toFunctor.map f.2)
      rw [← S.toFunctor.map_comp, ← S.toFunctor.map_comp]
      exact congrArg S.toFunctor.map (CategoryTheory.Prod.hom_ext (by simp) (a.hom.naturality f.2)) }
  comm m A n := by
    change ((S.balance m A _).hom ≫ (S.second m).map (μₗ F.toFunctor A n)) ≫
      (S.second m).map (a.hom.app _) = (S.second (m ⊙ᵣ A)).map (a.hom.app n) ≫
        (S.balance m A _).hom ≫ (S.second m).map (μₗ G.toFunctor A n)
    have w : (S.second (m ⊙ᵣ A)).map (a.hom.app n) ≫ (S.balance m A _).hom =
        (S.balance m A _).hom ≫ (S.second m).map (A ⊴ₗ a.hom.app n) := S.balance_second m A _
    erw [Category.assoc, reassoc_of% w, ← (S.second m).map_comp, a.comm, (S.second m).map_comp]
    rfl

/-- Restriction along the second variable preserves isomorphisms of module functors. -/
def pullLeftIso (a : F ≅ G) : S.pullLeft F ≅ S.pullLeft G where
  hom := S.pullLeftMap a.hom
  inv := S.pullLeftMap a.inv
  hom_inv_id := by
    apply Hom.ext
    ext i
    change (S.second i.1).map (a.hom.hom.app i.2) ≫ (S.second i.1).map (a.inv.hom.app i.2) = 𝟙 _
    erw [← (S.second i.1).map_comp, (ModuleFunctor.forget.mapIso a).hom_inv_id_app]
    exact (S.second i.1).map_id _
  inv_hom_id := by
    apply Hom.ext
    ext i
    change (S.second i.1).map (a.inv.hom.app i.2) ≫ (S.second i.1).map (a.hom.hom.app i.2) = 𝟙 _
    erw [← (S.second i.1).map_comp, (ModuleFunctor.forget.mapIso a).inv_hom_id_app]
    exact (S.second i.1).map_id _

end

namespace OuterActions
variable {C D E M N P R X : Type*} [Category* C] [Category* D] [Category* E] [Category* M]
    [Category* N] [Category* P] [Category* R] [Category* X]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalRightAction D M] [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction E P] [MonoidalRightAction C P] [MonoidalLeftAction D R] [MonoidalRightAction C R]
    [BimoduleCategory D E N] [BimoduleCategory E C P] [BimoduleCategory D C R]
    {W : BalancedBifunctor E N P R} (w : W.OuterActions D C)

/-- The first-variable slice `n ↦ W(n,p)` with its left lineator. -/
def leftSlice (p : P) : ModuleFunctor D N R where
  toFunctor := W.first p
  linear := w.leftLinear p

/-- Naturality of the slice in `p` is module naturality. -/
def leftSlices : P ⥤ ModuleFunctor D N R where
  obj := w.leftSlice
  map f := ⟨W.firstMap f, fun A n => (w.left_naturality A n f).symm⟩
  map_id p := by
    apply ModuleFunctor.Hom.ext
    ext n
    exact (W.second n).map_id p
  map_comp f g := by
    apply ModuleFunctor.Hom.ext
    ext n
    exact (W.second n).map_comp f g

/-- The first balancing is built into the family of slices `S(m,W(n,p))`. -/
def sliceFamily {k : Type*} [Field k] [Abelian M] [Abelian N] [Abelian P] [Abelian R] [Abelian X]
    [Linear k M] [Linear k N] [Linear k P] [Linear k R] [Linear k X]
    (hW : rightExactBalanced E N P R k W) (S : RightExactBalancedFunctor D M R X k) :
    P ⥤ RightExactBalancedFunctor D M N X k where
  obj p := ⟨S.obj.pullLeft (w.leftSlice p), pullLeft_rightExact (w.leftSlice p) k (hW.1 p) S⟩
  map f := ObjectProperty.homMk (S.obj.pullLeftMap (w.leftSlices.map f))
  map_id p := by
    apply ObjectProperty.hom_ext
    apply Hom.ext
    ext i
    change (S.obj.second i.1).map ((W.second i.2).map (𝟙 p)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply Hom.ext
    ext i
    change (S.obj.second i.1).map ((W.second i.2).map (f ≫ g)) =
      (S.obj.second i.1).map ((W.second i.2).map f) ≫ (S.obj.second i.1).map ((W.second i.2).map g)
    rw [Functor.map_comp, Functor.map_comp]

end OuterActions
end CatLib.BalancedBifunctor
