/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:34:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedComposition
public import CatLib.TensorCategory.Module.RestrictedTensor
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # Duality and balanced multiplication

Assume `pᘁ ⊗ m ∈ D` for all `p,m ∈ M`. Then any arrow
`m ⊗ n ⟶ p ⊗ q` factors through a balancing with middle object `pᘁ ⊗ m`.
Dinaturality implies that any other such factorization has the same image
under every balanced functor. This is the morphism calculation for `M ⊠_D N`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
namespace CatLib.RestrictedTensor
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

section
variable {m n p q x : C}

/-- Bend the first output leg in `m ⊗ n ⟶ p ⊗ q` to obtain `(pᘁ ⊗ m) ⊗ n ⟶ q`. -/
def bend (m n p q : C) : (m ⊗ n ⟶ p ⊗ q) ≃ ((pᘁ ⊗ m) ⊗ n ⟶ q) :=
  (tensorLeftHomEquiv (m ⊗ n) p (pᘁ) q).symm.trans
    (Iso.homCongr (α_ (pᘁ) m n).symm (Iso.refl q))

theorem bend_apply (f : m ⊗ n ⟶ p ⊗ q) :
    bend m n p q f = (α_ (pᘁ) m n).hom ≫
      (tensorLeftHomEquiv (m ⊗ n) p (pᘁ) q).symm f := by
  change _ ≫ _ ≫ 𝟙 _ = _
  rw [Category.comp_id, Iso.symm_inv]

/-- Bending a factorization through `x` moves the transpose of `f` to the second leg. -/
theorem bend_contract (f : m ⟶ p ⊗ x) (g : x ⊗ n ⟶ q) :
    bend m n p q ((f ⊗ₘ 𝟙 n) ≫ (α_ p x n).hom ≫ (𝟙 p ⊗ₘ g)) =
      (tensorLeftHomEquiv m p (pᘁ) x).symm f ▷ n ≫ g := by
  have h (a : m ⊗ n ⟶ p ⊗ x ⊗ n) :
      (tensorLeftHomEquiv (m ⊗ n) p (pᘁ) q).symm (a ≫ p ◁ g) = (tensorLeftHomEquiv (m ⊗ n) p (pᘁ) (x ⊗ n)).symm a ≫ g := by
    apply (tensorLeftHomEquiv (m ⊗ n) p (pᘁ) q).injective
    rw [Equiv.apply_symm_apply,tensorLeftHomEquiv_naturality,Equiv.apply_symm_apply]
  rw [bend_apply, ← Category.assoc, id_tensorHom, h, tensorLeftHomEquiv_tensor,
    Category.assoc, Iso.hom_inv_id_assoc, tensorHom_id]

/-- The universal left leg `m ⟶ p ⊗ (pᘁ ⊗ m)`. -/
def insertDual (m p : C) : m ⟶ p ⊗ (pᘁ ⊗ m) :=
  tensorLeftHomEquiv m p (pᘁ) _ (𝟙 _)

theorem insertDual_comp (f : m ⟶ p ⊗ x) :
    insertDual m p ≫ p ◁ (tensorLeftHomEquiv m p (pᘁ) x).symm f = f := by
  rw [insertDual, ← tensorLeftHomEquiv_naturality, Category.id_comp,Equiv.apply_symm_apply]

theorem contract_bend (f : m ⊗ n ⟶ p ⊗ q) :
    (insertDual m p ⊗ₘ 𝟙 n) ≫ (α_ p (pᘁ ⊗ m) n).hom ≫ (𝟙 p ⊗ₘ bend m n p q f) = f := by
  apply (bend m n p q).injective
  rw [bend_contract,insertDual,Equiv.symm_apply_apply,id_whiskerRight,Category.id_comp]

end

variable {D M N P : ObjectProperty C} [D.IsMonoidal] [RightStable D M] [LeftStable D N]
  {mul : ∀ {X Y}, M X → N Y → P (X ⊗ Y)}
  (dual : ∀ p m : M.FullSubcategory, D (p.objᘁ ⊗ m.obj))
  {E : Type*} [Category* E] (B : BalancedBifunctor D.FullSubcategory
    M.FullSubcategory N.FullSubcategory E)
  {m p r : M.FullSubcategory} {n q s : N.FullSubcategory}
local notation "T" => balanced D M N P mul

/-- The middle object of the canonical contraction. -/
def middle (p m : M.FullSubcategory) : D.FullSubcategory :=
  ⟨p.objᘁ ⊗ m.obj, dual p m⟩

/-- The image of an arbitrary morphism between products under a balanced functor. -/
def mapPair (m : M.FullSubcategory) (n : N.FullSubcategory)
    (p : M.FullSubcategory) (q : N.FullSubcategory) (a : m.obj ⊗ n.obj ⟶ p.obj ⊗ q.obj) :
    B.toFunctor.obj (m,n) ⟶ B.toFunctor.obj (p,q) :=
  B.contract (middle dual p m) (M.homMk (insertDual m.obj p.obj))
    (N.homMk (bend m.obj n.obj p.obj q.obj a))

include dual in
theorem mapPair_contract (x : D.FullSubcategory) (f : m ⟶ p ⊙ᵣ x) (g : x ⊙ₗ n ⟶ q) :
    mapPair dual B m n p q ((f.hom ⊗ₘ 𝟙 n.obj) ≫ (α_ _ _ _).hom ≫ (𝟙 p.obj ⊗ₘ g.hom)) =
      B.contract x f g := by
  let a : middle dual p m ⟶ x :=
    D.homMk ((tensorLeftHomEquiv m.obj p.obj (p.objᘁ) x.obj).symm f.hom)
  let t : m ⟶ p ⊙ᵣ middle dual p m := M.homMk (insertDual m.obj p.obj)
  have h : t ≫ p ⊴ᵣ a = f := M.hom_ext (insertDual_comp f.hom)
  have l := B.contract_dinatural a t g
  rw [h] at l
  rw [mapPair,bend_contract]
  exact l.symm

theorem pair_factorization (a : (T).toFunctor.obj (m,n) ⟶ (T).toFunctor.obj (p,q)) :
    (T).contract (middle dual p m) (M.homMk (insertDual m.obj p.obj))
      (N.homMk (bend m.obj n.obj p.obj q.obj a.hom)) = a :=
  P.hom_ext (contract_bend a.hom)

theorem mapPair_of_contract (x : D.FullSubcategory) (f : m ⟶ p ⊙ᵣ x) (g : x ⊙ₗ n ⟶ q) :
    mapPair dual B m n p q ((T).contract x f g).hom = B.contract x f g :=
  mapPair_contract dual B x f g

/-- Composition is determined by composing the two factorizations over `D`. -/
theorem mapPair_comp (a : (T).toFunctor.obj (m,n) ⟶ (T).toFunctor.obj (p,q))
    (b : (T).toFunctor.obj (p,q) ⟶ (T).toFunctor.obj (r,s)) :
    mapPair dual B m n r s (a ≫ b).hom =
      mapPair dual B m n p q a.hom ≫ mapPair dual B p q r s b.hom := by
  rw [← pair_factorization dual a, ← pair_factorization dual b,
    BalancedBifunctor.contract_comp, mapPair_of_contract, mapPair_of_contract,
    mapPair_of_contract, BalancedBifunctor.contract_comp]

theorem mapPair_pure (f : m ⟶ p) (g : n ⟶ q) :
    mapPair dual B m n p q ((T).toFunctor.map (f ×ₘ g)).hom = B.toFunctor.map (f ×ₘ g) := by
  rw [← (T).contract_unit, mapPair_of_contract, B.contract_unit]

omit [RightRigidCategory C] in
theorem contract_id (m : M.FullSubcategory) (x : D.FullSubcategory) (n : N.FullSubcategory) :
    B.contract x (𝟙 (m ⊙ᵣ x)) (𝟙 (x ⊙ₗ n)) = (B.balance m x n).hom := by
  unfold BalancedBifunctor.contract
  rw [show (𝟙 (m ⊙ᵣ x) ×ₘ 𝟙 n) = 𝟙 _ from rfl,show (𝟙 m ×ₘ 𝟙 (x ⊙ₗ n)) = 𝟙 _ from rfl,
    B.toFunctor.map_id,B.toFunctor.map_id,Category.id_comp,Category.comp_id]

theorem mapPair_balance (m : M.FullSubcategory) (x : D.FullSubcategory) (n : N.FullSubcategory) :
    mapPair dual B (m ⊙ᵣ x) n m (x ⊙ₗ n) ((T).balance m x n).hom.hom = (B.balance m x n).hom := by
  rw [← contract_id (T),mapPair_of_contract,contract_id]

include dual in
/-- Natural transformations respecting the balancing are natural with respect to
all ambient arrows between tensor products. -/
theorem naturality_pair {F G : P.FullSubcategory ⥤ E}
    (α : (T).postcompose F ⟶ (T).postcompose G)
    (a : (T).toFunctor.obj (m,n) ⟶ (T).toFunctor.obj (p,q)) :
    F.map a ≫ α.hom.app (p,q) = α.hom.app (m,n) ≫ G.map a := by
  rw [← pair_factorization dual a, ← BalancedBifunctor.postcompose_contract,
    ← BalancedBifunctor.postcompose_contract]
  exact α.contract_naturality _ _ _

section Linear
variable (k : Type*) [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [Preadditive E] [Linear k E]

omit [Preadditive E] [Linear k E] in
/-- The transpose used to compute the second leg is linear. -/
def bendLinear (a b c d : C) :
    (a ⊗ b ⟶ c ⊗ d) →ₗ[k] ((cᘁ ⊗ a) ⊗ b ⟶ d) where
  toFun := bend a b c d
  map_add' f g := by
    simp only [bend_apply]
    change _ ≫ (tensorLeftHomLinearEquiv k _ c (cᘁ) d).symm (f + g) = _
    rw [map_add, Preadditive.comp_add]
    rfl
  map_smul' r f := by
    simp only [bend_apply, RingHom.id_apply]
    change _ ≫ (tensorLeftHomLinearEquiv k _ c (cᘁ) d).symm (r • f) = _
    rw [map_smul, Linear.comp_smul]
    rfl

/-- Linearity in the second variable suffices for the action on all Hom spaces. -/
def mapPairLinear (m : M.FullSubcategory) (n : N.FullSubcategory)
    (p : M.FullSubcategory) (q : N.FullSubcategory)
    [(Prod.sectR p N.FullSubcategory ⋙ B.toFunctor).Additive]
    [(Prod.sectR p N.FullSubcategory ⋙ B.toFunctor).Linear k] :
    (m.obj ⊗ n.obj ⟶ p.obj ⊗ q.obj) →ₗ[k] (B.toFunctor.obj (m,n) ⟶ B.toFunctor.obj (p,q)) := by
  let H := Prod.sectR p N.FullSubcategory ⋙ B.toFunctor
  let a := middle dual p m
  let f : m ⟶ p ⊙ᵣ a := M.homMk (insertDual m.obj p.obj)
  let L : (m.obj ⊗ n.obj ⟶ p.obj ⊗ q.obj) →ₗ[k] (a ⊙ₗ n ⟶ q) :=
    { toFun := fun w => N.homMk (bend _ _ _ _ w)
      map_add' := fun x y => N.hom_ext ((bendLinear k _ _ _ _).map_add x y)
      map_smul' := fun r x => N.hom_ext ((bendLinear k _ _ _ _).map_smul r x) }
  exact { toFun := fun w => mapPair dual B m n p q w
          map_add' := fun x y => by
            change _ ≫ _ ≫ H.map (L (x + y)) = _
            rw [map_add,Functor.map_add,Preadditive.comp_add,Preadditive.comp_add]
            rfl
          map_smul' := fun r x => by
            change _ ≫ _ ≫ H.map (L (r • x)) = _
            rw [map_smul,Functor.map_smul,Linear.comp_smul,Linear.comp_smul]
            rfl }
end Linear

end CatLib.RestrictedTensor
