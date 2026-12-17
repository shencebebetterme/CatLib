/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:41:47 +08:00
-/
module

public import CatLib.FusionCategory.RelativeProduct.Projection
public import CatLib.FusionCategory.SubcategoryLattice
public import CatLib.TensorCategory.Module.BalancedDuality

/-! # Factoring tensor morphisms through the intersection

For fusion subcategories `S,T`, a morphism `m ⊗ n → p ⊗ q` has a canonical
factorization through the object `x = (pᘁ ⊗ m)_T ∈ S ∩ T`. The left arrow
`m → p ⊗ x` depends only on `m,p`. The right arrow `x ⊗ n → q` depends
linearly on the original morphism. Dinaturality identifies the value of
this factorization under a balanced functor with that of every other
factorization. The argument works without a braiding on the ambient category.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory RestrictedTensor
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] (S T : ClosedSimpleClasses k C)
local notation "Ω" => S ⊓ T

instance infRightStable : RightStable (Ω).property S.property where
  tensor h g := ObjectProperty.prop_tensor h ((property_le_iff _ S).mpr inf_le_left _ g)

instance infLeftStable : LeftStable (Ω).property T.property where
  tensor h g := ObjectProperty.prop_tensor ((property_le_iff _ T).mpr inf_le_right _ h) g

namespace Intersection

/-- The part of `pᘁ ⊗ m` supported in the second subcategory. -/
abbrev part (p m : S.Category) := T.supportedPart (p.objᘁ ⊗ m.obj)

/-- The fixed middle object of a factorization across `S ∩ T`. -/
def middle (p m : S.Category) : (Ω).Category := by
  let a := part S T p m
  refine ⟨a.obj,?_⟩
  rw [property_inf]
  exact ⟨S.property.prop_of_mono a.ι
    (ObjectProperty.prop_tensor (S.rightDual_mem p.property) m.property), a.supported⟩

/-- Insert the right dual of `p` and project to the supported summand. -/
def first (p m : S.Category) : m ⟶ p ⊙ᵣ middle S T p m :=
  S.property.homMk (insertDual m.obj p.obj ≫ p.obj ◁ T.projection (part S T p m))

variable {S T} {m p r : S.Category} {n q s : T.Category}

/-- Bend the output `p`, then restrict to the supported summand. -/
def second (f : m.obj ⊗ n.obj ⟶ p.obj ⊗ q.obj) : middle S T p m ⊙ₗ n ⟶ q :=
  T.property.homMk ((part S T p m).ι ▷ n.obj ≫ bend m.obj n.obj p.obj q.obj f)

/-- In the ambient category the contraction of the two legs recovers the original map. -/
theorem factorization (a : m.obj ⊗ n.obj ⟶ p.obj ⊗ q.obj) :
    ((first S T p m).hom ⊗ₘ 𝟙 n.obj) ≫ (α_ _ _ _).hom ≫
      (𝟙 p.obj ⊗ₘ (second (m := m) (p := p) (n := n) (q := q) a).hom) = a := by
  let b := part S T p m
  apply (bend m.obj n.obj p.obj q.obj).injective
  rw [bend_contract]
  let e := tensorLeftHomEquiv m.obj p.obj (p.objᘁ) b.obj
  have t : e.symm (first S T p m).hom = T.projection b := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change insertDual _ _ ≫ p.obj ◁ T.projection b = _
    rw [insertDual, ← tensorLeftHomEquiv_naturality, Category.id_comp]
  exact (congrArg (fun u => u ▷ n.obj ≫ (b.ι ▷ n.obj ≫ bend _ _ _ _ a)) t).trans
    (T.projection_tensor_right b n.property q.property _)

variable {E : Type*} [Category* E]
  (B : BalancedBifunctor (S ⊓ T).Category S.Category T.Category E)

/-- The action of a balanced functor on an arbitrary arrow between pairs. -/
def map (m : S.Category) (n : T.Category) (p : S.Category) (q : T.Category)
    (a : m.obj ⊗ n.obj ⟶ p.obj ⊗ q.obj) : B.toFunctor.obj (m,n) ⟶ B.toFunctor.obj (p,q) :=
  B.contract (middle S T p m) (first S T p m) (second (n := n) (q := q) a)

/-- The value on a contraction can be computed with its given middle object.
The projection formula makes the transpose of the first leg factor through
the fixed middle object. -/
theorem map_contract (x : (S ⊓ T).Category) (f : m ⟶ p ⊙ᵣ x) (g : x ⊙ₗ n ⟶ q) :
    map B m n p q ((f.hom ⊗ₘ 𝟙 n.obj) ≫ (α_ _ _ _).hom ≫ (𝟙 p.obj ⊗ₘ g.hom)) =
      B.contract x f g := by
  let b := part S T p m
  let t := (tensorLeftHomEquiv m.obj p.obj (p.objᘁ) x.obj).symm f.hom
  let u : middle S T p m ⟶ x := (S ⊓ T).property.homMk (b.ι ≫ t)
  have hx : T.property x.obj := (property_le_iff _ T).mpr inf_le_right _ x.property
  have h : first S T p m ≫ p ⊴ᵣ u = f := by
    apply S.property.hom_ext
    change (insertDual _ _ ≫ p.obj ◁ T.projection b) ≫ p.obj ◁ (b.ι ≫ t) = f.hom
    rw [Category.assoc, ← whiskerLeft_comp, T.projection_ι_comp b hx t]
    exact insertDual_comp _
  have w := B.contract_dinatural u (first S T p m) g
  rw [h] at w
  refine Eq.trans ?_ w.symm
  unfold map
  congr 1
  apply T.property.hom_ext
  change b.ι ▷ n.obj ≫ bend m.obj n.obj p.obj q.obj _ = (b.ι ≫ t) ▷ n.obj ≫ g.hom
  rw [bend_contract, comp_whiskerRight, Category.assoc]

end Intersection
end CatLib.ClosedSimpleClasses
