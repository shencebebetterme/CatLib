/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:13:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedPrecomposition
public import CatLib.TensorCategory.Module.RightLinearOpposite
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-! # The balanced functor category is invariant under input equivalences

A pair of module isomorphisms `F H ≅ id` and `G I ≅ id` cancels the
composite pullback on balanced functors. This argument works without
additivity or finiteness assumptions.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
open Functor.LaxLeftLinear Functor.LeftLinear Functor.OplaxRightLinear Functor.RightLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {D M N M' N' P : Type*} [Category* D] [MonoidalCategory D]
    [Category* M] [Category* N] [Category* M'] [Category* N'] [Category* P]
    [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction D M'] [MonoidalLeftAction D N']
open MonoidalOpposite Functor.OplaxLeftLinear
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] ModuleFunctor.toRightLinear
variable (F : ModuleFunctor Dᴹᵒᵖ M' M) (G : ModuleFunctor D N' N)
    (H : ModuleFunctor Dᴹᵒᵖ M M') (I : ModuleFunctor D N N')
    (a : H.comp F ≅ ModuleFunctor.id Dᴹᵒᵖ M) (b : I.comp G ≅ ModuleFunctor.id D N)

include a in
theorem cancel_right (m : M) (d : D) :
    (F.toFunctor.map (δᵣ H.toFunctor m d) ≫ δᵣ F.toFunctor (H.toFunctor.obj m) d) ≫
      a.hom.hom.app m ⊵ᵣ d = a.hom.hom.app (m ⊙ᵣ d) := by
  apply (cancel_epi (μₗ (H.comp F).toFunctor (mop d) m)).mp
  have e := a.hom.comm (mop d) m
  change _ ≫ _ = _ ≫ 𝟙 _ at e
  rw [Category.comp_id] at e
  change _ ≫ δₗ (H.comp F).toFunctor (mop d) m ≫ _ = _
  erw [μₗ_comp_δₗ_assoc, e]
  rfl

include b in
theorem cancel_left (d : D) (n : N) :
    (μₗ G.toFunctor d (I.toFunctor.obj n) ≫ G.toFunctor.map (μₗ I.toFunctor d n)) ≫
      b.hom.hom.app (d ⊙ₗ n) = d ⊴ₗ b.hom.hom.app n := by
  have e := b.hom.comm d n
  change _ ≫ _ = _ ≫ 𝟙 _ at e
  rw [Category.comp_id] at e
  exact e

theorem balance_eq_contract (B : BalancedBifunctor D M N P) (m : M) (d : D) (n : N) :
    (B.balance m d n).hom = B.contract d (𝟙 (m ⊙ᵣ d)) (𝟙 (d ⊙ₗ n)) := by
  erw [contract_eq, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]

/-- Cancelling two successive changes of inputs preserves the balancing. -/
def cancelInputs (B : BalancedBifunctor D M N P) :
    (B.precompose F.toFunctor G.toFunctor).precompose H.toFunctor I.toFunctor ≅ B := by
  let u : H.toFunctor ⋙ F.toFunctor ≅ 𝟭 M := ModuleFunctor.forget.mapIso a
  let v : I.toFunctor ⋙ G.toFunctor ≅ 𝟭 N := ModuleFunctor.forget.mapIso b
  refine isoMk (NatIso.ofComponents (fun i => B.toFunctor.mapIso ((u.app i.1).prod (v.app i.2))) ?_) ?_
  · intro i j f
    change B.toFunctor.map ((H.toFunctor ⋙ F.toFunctor).map f.1 ×ₘ
      (I.toFunctor ⋙ G.toFunctor).map f.2) ≫ B.toFunctor.map (u.hom.app j.1 ×ₘ v.hom.app j.2) =
      B.toFunctor.map (u.hom.app i.1 ×ₘ v.hom.app i.2) ≫ B.toFunctor.map (f.1 ×ₘ f.2)
    rw [← B.toFunctor.map_comp, ← B.toFunctor.map_comp]
    exact congrArg B.toFunctor.map (CategoryTheory.Prod.hom_ext
      (u.hom.naturality f.1) (v.hom.naturality f.2))
  · intro m d n
    change ((B.precompose F.toFunctor G.toFunctor).pullBalance H.toFunctor I.toFunctor m d n).hom ≫
        B.toFunctor.map (a.hom.hom.app m ×ₘ b.hom.hom.app (d ⊙ₗ n)) =
      B.toFunctor.map (a.hom.hom.app (m ⊙ᵣ d) ×ₘ b.hom.hom.app n) ≫ (B.balance m d n).hom
    rw [pullBalance_hom, precompose_contract, contract_map, cancel_right F H a,
      cancel_left G I b, balance_eq_contract, map_contract]
    erw [Category.comp_id, Category.comp_id]

/-- Both changes of variables cancel naturally in the balanced pairing. -/
def cancelPrecomposition (P : Type*) [Category* P] :
    precomposition (D := D) (P := P) F.toFunctor G.toFunctor ⋙ precomposition (D := D) H.toFunctor I.toFunctor ≅ 𝟭 _ :=
  NatIso.ofComponents (fun B => cancelInputs F G H I a b B) (by
    intro B B' f
    apply Hom.ext
    ext i
    exact (f.hom.naturality (a.hom.hom.app i.1 ×ₘ b.hom.hom.app i.2)).symm)


/-- Restriction along module equivalences is an equivalence of categories
of balanced bifunctors. -/
def inputEquivalence (F : ModuleEquivalence Dᴹᵒᵖ M' M) (G : ModuleEquivalence D N' N) :
    BalancedBifunctor D M N P ≌ BalancedBifunctor D M' N' P :=
  CategoryTheory.Equivalence.mk
    (precomposition (D := D) F.toFunctor G.toFunctor)
    (precomposition (D := D) F.inverse.toFunctor G.inverse.toFunctor)
    (cancelPrecomposition _ _ _ _ F.counitIso G.counitIso P).symm
    (cancelPrecomposition _ _ _ _ F.unitIso.symm G.unitIso.symm P)

end CatLib.BalancedBifunctor
