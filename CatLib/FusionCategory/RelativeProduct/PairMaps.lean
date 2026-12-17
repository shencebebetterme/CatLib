/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:43:20 +08:00
-/
module

public import CatLib.FusionCategory.RelativeProduct.Contraction
public import CatLib.TensorCategory.Module.RelativeDelignePairs

/-! # The action of a balanced bifunctor on tensor products

For `S,T` inside a fusion category, multiplication `S × T → S ∨ T`
is balanced over `S ∩ T`. The supported contraction gives a linear
map on Hom spaces of tensor products that preserves composition.
It also gives naturality on these Hom spaces for any transformation
compatible with the balancing.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] (S T : ClosedSimpleClasses k C)

/-- Products of objects from the two factors lie in their join. -/
theorem tensor_mem_sup {X Y : C} (hx : S.property X) (hy : T.property Y) :
    (S ⊔ T).property (X ⊗ Y) :=
  ObjectProperty.prop_tensor ((property_le_iff S (S ⊔ T)).mpr le_sup_left _ hx)
    ((property_le_iff T (S ⊔ T)).mpr le_sup_right _ hy)

/-- Multiplication balanced over the common full subcategory. -/
abbrev balancedTensor := RestrictedTensor.balanced (S ⊓ T).property S.property T.property
  (S ⊔ T).property (S.tensor_mem_sup T)

namespace Intersection
variable {S T} {m p r : S.Category} {n q s : T.Category}
  {E : Type*} [Category* E] (B : BalancedBifunctor (S ⊓ T).Category S.Category T.Category E)
local notation "U" => balancedTensor S T

/-- Factor an arrow in the join across the balancing by `(pᘁ ⊗ m)_T`. -/
theorem factor_pair (a : (U).toFunctor.obj (m,n) ⟶ (U).toFunctor.obj (p,q)) :
    (U).contract (middle S T p m) (first S T p m) (second (n := n) (q := q) a.hom) = a :=
  (S ⊔ T).property.hom_ext (factorization a.hom)

theorem map_of_contract (x : (S ⊓ T).Category) (f : m ⟶ p ⊙ᵣ x) (g : x ⊙ₗ n ⟶ q) :
    map B m n p q ((U).contract x f g).hom = B.contract x f g :=
  map_contract B x f g

/-- Balanced contraction respects composition, including changes of the middle factor. -/
theorem map_comp (a : (U).toFunctor.obj (m,n) ⟶ (U).toFunctor.obj (p,q))
    (b : (U).toFunctor.obj (p,q) ⟶ (U).toFunctor.obj (r,s)) :
    map B m n r s (a ≫ b).hom = map B m n p q a.hom ≫ map B p q r s b.hom := by
  rw [← factor_pair a, ← factor_pair b, BalancedBifunctor.contract_comp,
    map_of_contract, map_of_contract, map_of_contract, BalancedBifunctor.contract_comp]

theorem map_pure (f : m ⟶ p) (g : n ⟶ q) :
    map B m n p q ((U).toFunctor.map (f ×ₘ g)).hom = B.toFunctor.map (f ×ₘ g) := by
  rw [← (U).contract_unit, map_of_contract, B.contract_unit]

theorem map_balance (m : S.Category) (x : (S ⊓ T).Category) (n : T.Category) :
    map B (m ⊙ᵣ x) n m (x ⊙ₗ n) ((U).balance m x n).hom.hom = (B.balance m x n).hom := by
  rw [← RestrictedTensor.contract_id (U), map_of_contract, RestrictedTensor.contract_id]

/-- Naturality for all contractions follows from compatibility with balancing. -/
theorem naturality {F G : (S ⊔ T).Category ⥤ E}
    (α : (U).postcompose F ⟶ (U).postcompose G)
    (a : (U).toFunctor.obj (m,n) ⟶ (U).toFunctor.obj (p,q)) :
    F.map a ≫ α.hom.app (p,q) = α.hom.app (m,n) ≫ G.map a := by
  rw [← factor_pair a, ← BalancedBifunctor.postcompose_contract,
    ← BalancedBifunctor.postcompose_contract]
  exact α.contract_naturality _ _ _

/-- The right leg is linear because restriction to the fixed summand is
precomposition by a fixed arrow. -/
def secondLinear (m : S.Category) (n : T.Category) (p : S.Category) (q : T.Category) :
    (m.obj ⊗ n.obj ⟶ p.obj ⊗ q.obj) →ₗ[k] (middle S T p m ⊙ₗ n ⟶ q) where
  toFun f := second f
  map_add' f g := by
    apply T.property.hom_ext
    let L := RestrictedTensor.bendLinear k m.obj n.obj p.obj q.obj
    change _ ≫ L (f + g) = _
    rw [map_add, Preadditive.comp_add]
    rfl
  map_smul' c f := by
    apply T.property.hom_ext
    let L := RestrictedTensor.bendLinear k m.obj n.obj p.obj q.obj
    change _ ≫ L (c • f) = _
    rw [map_smul, Linear.comp_smul]
    rfl

variable [Abelian E] [Linear k E]

/-- The universal map on all tensor-product arrows for a right-exact balanced functor. -/
def pairMaps (H : RightExactBalancedFunctor (S ⊓ T).Category S.Category T.Category E k) :
    BalancedBifunctor.PairMaps k (U) H.obj := by
  letI (p : S.Category) : (Prod.sectR p T.Category ⋙ H.obj.toFunctor).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (H.property.2 p).1
  letI (p : S.Category) : (Prod.sectR p T.Category ⋙ H.obj.toFunctor).Linear k :=
    (H.property.2 p).2
  refine {
    map := fun x y => {
      toFun := fun f => map H.obj x.1 x.2 y.1 y.2 f.hom
      map_add' := ?_
      map_smul' := ?_ }
    map_comp := fun f g => map_comp H.obj f g
    map_pure := fun f => map_pure H.obj f.1 f.2
    map_balance := fun m x n => map_balance H.obj m x n }
  · intro f g
    let L := secondLinear x.1 x.2 y.1 y.2
    let K := Prod.sectR y.1 T.Category ⋙ H.obj.toFunctor
    change _ ≫ _ ≫ K.map (L (f.hom + g.hom)) = _
    rw [map_add, Functor.map_add, Preadditive.comp_add, Preadditive.comp_add]
    rfl
  · intro c f
    let L := secondLinear x.1 x.2 y.1 y.2
    let K := Prod.sectR y.1 T.Category ⋙ H.obj.toFunctor
    change _ ≫ _ ≫ K.map (L (c • f.hom)) = _
    rw [map_smul, Functor.map_smul, Linear.comp_smul, Linear.comp_smul]
    rfl

end Intersection
end CatLib.ClosedSimpleClasses
