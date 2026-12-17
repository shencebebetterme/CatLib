/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:09:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.OuterContractions

/-! # Pulling a balancing back along module functors

The balancing of `B(Fm,Gn)` is a contraction through `d`. Its two legs
are the inverse right lineator `F(m · d) → Fm · d` and the left lineator
`d · Gn → G(d · n)`. Dinaturality and composition of contractions give
the balancing laws for arbitrary strong module functors.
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
    (B : BalancedBifunctor D M N P)
    (F : M' ⥤ M) [F.RightLinear D] (G : N' ⥤ N) [G.LeftLinear D]

/-- The pullback balancing at a single triple `(m,d,n)`. -/
def pullBalance (m : M') (d : D) (n : N') :
    B.toFunctor.obj (F.obj (m ⊙ᵣ d), G.obj n) ≅ B.toFunctor.obj (F.obj m,G.obj (d ⊙ₗ n)) :=
  (B.first (G.obj n)).mapIso (μᵣIso F m d).symm ≪≫ B.balance (F.obj m) d (G.obj n) ≪≫
    (B.second (F.obj m)).mapIso (μₗIso G d n)

theorem pullBalance_hom (m : M') (d : D) (n : N') :
    (B.pullBalance F G m d n).hom = B.contract d (δᵣ F m d) (μₗ G d n) := rfl

/-- Precompose a balanced pairing with strong module functors on its inputs. -/
def precompose : BalancedBifunctor D M' N' P where
  toFunctor := (F.prod G) ⋙ B.toFunctor
  balance := B.pullBalance F G
  naturality {m m' x x' n n'} f a g := by
    change B.toFunctor.map (F.map (f ⊙ᵣₘ a) ×ₘ G.map g) ≫ _ =
      _ ≫ B.toFunctor.map (F.map f ×ₘ G.map (a ⊙ₗₘ g))
    rw [pullBalance_hom, pullBalance_hom, map_contract, contract_map,
      MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      F.map_comp, Category.assoc, δᵣ_naturality_right, ← Category.assoc,
      δᵣ_naturality_left, contract_dinatural, μₗ_naturality_right,
      μₗ_naturality_left_assoc, G.map_comp]
  associativity m x y n := by
    change B.toFunctor.map (F.map (αᵣ m x y).hom ×ₘ G.map (𝟙 n)) ≫ _ ≫ _ =
      _ ≫ B.toFunctor.map (F.map (𝟙 m) ×ₘ G.map (αₗ x y n).hom)
    rw [pullBalance_hom, pullBalance_hom, pullBalance_hom, contract_comp, map_contract,
      contract_map, F.map_id, G.map_id, MonoidalLeftAction.actionHomRight_id,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp, Category.comp_id,
      δᵣ_associativity_inv, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp,
      μₗ_associativity]
  unit m n := by
    change _ ≫ B.toFunctor.map (F.map (𝟙 m) ×ₘ G.map (λₗ[D] n).hom) =
      B.toFunctor.map (F.map (ρᵣ[D] m).hom ×ₘ G.map (𝟙 n))
    rw [pullBalance_hom, contract_map, F.map_id, G.map_id, MonoidalRightAction.id_actionHomLeft,
      Category.comp_id, ← μₗ_unitality]
    simpa only [← δᵣ_unitality_hom F, Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      B.contract_unit (F.map (ρᵣ[D] m).hom) (𝟙 (G.obj n))

/-- Balanced transformations pull back componentwise to the input categories. -/
def precomposition :
    BalancedBifunctor D M N P ⥤ BalancedBifunctor D M' N' P where
  obj B := B.precompose F G
  map a := {
    hom := Functor.whiskerLeft (F.prod G) a.hom
    comm m d n := a.contract_naturality d (δᵣ F m d) (μₗ G d n) }


/-- Fixing the second input gives the ordinary composite `F ⋙ B(-,Gn)`. -/
theorem precompose_first (n : N') :
    (B.precompose F G).first n = F ⋙ B.first (G.obj n) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro m m' f
  change B.toFunctor.map (F.map f ×ₘ G.map (𝟙 n)) = _ ≫ _ ≫ _
  simp
  erw [Category.id_comp]

/-- Fixing the first input gives the ordinary composite `G ⋙ B(Fm,-)`. -/
theorem precompose_second (m : M') :
    (B.precompose F G).second m = G ⋙ B.second (F.obj m) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro n n' g
  change B.toFunctor.map (F.map (𝟙 m) ×ₘ G.map g) = _ ≫ _ ≫ _
  simp
  erw [Category.id_comp]

/-- Pullback acts on the two legs separately, inserting the two lineators. -/
theorem precompose_contract {m p : M'} {n q : N'} (d : D) (f : m ⟶ p ⊙ᵣ d) (g : d ⊙ₗ n ⟶ q) :
    (B.precompose F G).contract d f g =
      B.contract d (F.map f ≫ δᵣ F p d) (μₗ G d n ≫ G.map g) := by
  change B.toFunctor.map (F.map f ×ₘ G.map (𝟙 n)) ≫ (B.pullBalance F G p d n).hom ≫
    B.toFunctor.map (F.map (𝟙 p) ×ₘ G.map g) = _
  rw [pullBalance_hom, G.map_id, F.map_id, contract_map, map_contract,
    MonoidalRightAction.id_actionHomLeft, MonoidalLeftAction.actionHomRight_id,
    Category.comp_id, Category.id_comp]

end CatLib.BalancedBifunctor
