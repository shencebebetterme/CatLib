/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:49:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.TripleBalanceLaws
public import CatLib.TensorCategory.Module.BalancedTriple
public import CatLib.TensorCategory.Module.BalanceOnGenerators

/-!
# Descending one bracketing through the other

Given `U : M ⊠_D N ≃ L` and `V : L ⊠_E P ≃ Y`, factor the other
bracketing `S(m,W(n,p))` through `V(U(m,n),p)`. Only `U` and `V` need
to be universal. The factorization respects both inner balancings.

See Douglas, Schommer-Pries and Snyder, *The balanced tensor product of
module categories*, §3, for the balanced universal property.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory MonoidalRightAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v

variable {k : Type*} [Field k] {C D E K M N P L R : Type*} {X : Type u}
    [Category* C] [Category* D] [Category* E] [Category* K]
    [Category* M] [Category* N] [Category* P] [Category* L] [Category* R] [Category.{v} X]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory K]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction E P] [MonoidalRightAction K P]
    [MonoidalLeftAction C L] [MonoidalRightAction E L]
    [MonoidalLeftAction D R] [MonoidalRightAction K R]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory E K P]
    [BimoduleCategory C E L] [BimoduleCategory D K R]
    [Abelian M] [Abelian N] [Abelian P] [Abelian L] [Abelian R] [Abelian X]
    [Linear k M] [Linear k N] [Linear k P] [Linear k L] [Linear k R] [Linear k X]
    (U : BimoduleTensorProduct.{v,u} k C D E M N L)
    (W : RightExactBalancedFunctor E N P R k) (w : W.obj.OuterActions D K)
    (S : RightExactBalancedFunctor D M R X k)
    [∀ e : E, PreservesFiniteColimits (actionRight L e)]
    [∀ e : E, (actionRight L e).Linear k]

local notation "T" => U.toRelativeDeligneTensorProduct
local notation "B" => w.sliceFamily W.property S
local notation "𝒴" => U.toRelativeDeligneTensorProduct.liftFamily (B)
local notation "mn" m:max n:max => U.tensor.obj.toFunctor.obj (m,n)
local notation "a" p:max m:max n:max => U.toRelativeDeligneTensorProduct.familyIso (B) p m n


variable [∀ p : P, Projective p]

/-- Factor the first two inputs of `S(m,W(n,p))` through `U`. -/
def triplePairing : RightExactBalancedFunctor E L P X k := by
  refine ⟨(T).balancedOfPure (B) (U.tripleBalance W w S)
    (U.tripleBalance_natural W w S) (U.tripleBalance_assoc W w S) (U.tripleBalance_unit W w S),
    (T).familyBifunctor_exact (B) ?_ ?_⟩
  · intro p p' f g m n
    let : PreservesFiniteColimits (W.obj.second n) := (W.property.2 n).1
    let : PreservesFiniteColimits (S.obj.second m) := (S.property.2 m).1
    let : (W.obj.second n).Additive := rightExactFunctor_le_additiveFunctor _ _ _ (W.property.2 n).1
    let : (S.obj.second m).Additive := rightExactFunctor_le_additiveFunctor _ _ _ (S.property.2 m).1
    exact ((W.obj.second n) ⋙ S.obj.second m).map_add (f := f) (g := g)
  · intro p p' f r m n
    let : (W.obj.second n).Linear k := (W.property.2 n).2
    let : (S.obj.second m).Linear k := (S.property.2 m).2
    exact ((W.obj.second n) ⋙ S.obj.second m).map_smul r f

variable {Y : Type u} [Category.{v} Y] [Abelian Y] [Linear k Y]
    (V : RelativeDeligneTensorProduct.{v,u} (C := E) (M := L) (N := P) (P := Y) k)

/-- The right-associated functor descends along the left-associated one. -/
def tripleLift : RightExactLinearFunctor k Y X := V.lift (U.triplePairing W w S)

local notation "J" => U.tripleLift W w S V
local notation "j" l:max p:max =>
  Iso.app (BalancedBifunctor.forget.mapIso (V.liftIso (U.triplePairing W w S))) (l,p)

/-- The comparison map `J(V(U(m,n),p)) ≅ S(m,W(n,p))`. -/
def tripleLiftIso :
    U.tensor.obj.tripleLeft V.tensor.obj ⋙ (J).obj ≅ W.obj.tripleRight S.obj :=
  NatIso.ofComponents (fun t => j (mn t.1 t.2.1) t.2.2 ≪≫ a t.2.2 t.1 t.2.1) (by
    rintro ⟨m,n,p⟩ ⟨m',n',p'⟩ f
    let d := f.1
    let g := f.2.1
    let h := f.2.2
    have q := (V.liftIso (U.triplePairing W w S)).hom.hom.naturality
      (U.tensor.obj.toFunctor.map (d ×ₘ g) ×ₘ h)
    change (J).obj.map _ ≫ (j (mn m' n') p').hom ≫ (a p' m' n').hom =
      ((j (mn m n) p).hom ≫ (a p m n).hom) ≫ S.obj.toFunctor.map (d ×ₘ W.obj.toFunctor.map (g ×ₘ h))
    erw [reassoc_of% q]
    change _ ≫ ((T).familyBifunctor (B)).map (U.tensor.obj.toFunctor.map (d ×ₘ g) ×ₘ h) ≫ _ = _
    rw [RelativeDeligneTensorProduct.familyBifunctor_map, Category.assoc, U.tripleLast W w S, (T).familyIso_input_assoc,
      Category.assoc]
    change _ ≫ _ ≫ S.obj.toFunctor.map (d ×ₘ W.obj.toFunctor.map (g ×ₘ 𝟙 p)) ≫
      S.obj.toFunctor.map (𝟙 m' ×ₘ W.obj.toFunctor.map (𝟙 n' ×ₘ h)) = _
    simp [← S.obj.toFunctor.map_comp, ← W.obj.toFunctor.map_comp]
    rfl)

local notation "i" => U.tripleLiftIso W w S V

/-- The inner balancing over `D` is preserved by the descended comparison. -/
theorem tripleLiftIso_balance₁ (d : D) (m : M) (n : N) (p : P) :
    (J).obj.map ((V.tensor.obj.first p).map (U.tensor.obj.balance m d n).hom) ≫
        (i).hom.app (m,d ⊙ₗ n,p) =
      (i).hom.app (m ⊙ᵣ d,n,p) ≫ (S.obj.balance m d (W.obj.toFunctor.obj (n,p))).hom ≫
        (S.obj.second m).map (w.leftIso d n p).hom := by
  have t := (V.liftIso (U.triplePairing W w S)).hom.hom.naturality
    ((U.tensor.obj.balance m d n).hom ×ₘ 𝟙 p)
  change _ ≫ (j (mn m (d ⊙ₗ n)) p).hom ≫ _ = ((_ ≫ _) ≫ _ ≫ _)
  erw [reassoc_of% t]
  change _ ≫ ((T).familyBifunctor (B)).map (_ ×ₘ 𝟙 p) ≫ _ = _
  rw [RelativeDeligneTensorProduct.familyBifunctor_first, Category.assoc]
  exact congrArg ((j (mn (m ⊙ᵣ d) n) p).hom ≫ ·) (((T).liftIso ((B).obj p)).hom.comm m d n)

/-- The inner balancing over `E` commutes with the same comparison. -/
theorem tripleLiftIso_balance₂ (e : E) (m : M) (n : N) (p : P) :
    (J).obj.map ((V.tensor.obj.first p).map (U.outer.rightIso m n e).inv ≫
      (V.tensor.obj.balance (mn m n) e p).hom) ≫ (i).hom.app (m,n,e ⊙ₗ p) =
      (i).hom.app (m,n ⊙ᵣ e,p) ≫ (S.obj.second m).map (W.obj.balance n e p).hom := by
  have t := (V.liftIso (U.triplePairing W w S)).hom.hom.naturality
    ((U.outer.rightIso m n e).inv ×ₘ 𝟙 p)
  have r := (V.liftIso (U.triplePairing W w S)).hom.comm (mn m n) e p
  change _ ≫ (j (mn m n) (e ⊙ₗ p)).hom ≫ (a (e ⊙ₗ p) m n).hom =
    ((j (mn m (n ⊙ᵣ e)) p).hom ≫ _) ≫ _
  rw [CategoryTheory.Functor.map_comp, Category.assoc]
  erw [reassoc_of% r, reassoc_of% t]
  change _ ≫ ((T).familyBifunctor (B)).map (_ ×ₘ 𝟙 p) ≫
    (U.tripleBalance W w S e p).hom.app (mn m n) ≫ _ = _
  rw [RelativeDeligneTensorProduct.familyBifunctor_first, tripleBalance_app,
    ← ((𝒴).obj p).map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.assoc]
  rfl

end CatLib.BimoduleTensorProduct
