/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:03:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.TripleLineatorBalance
public import CatLib.TensorCategory.Module.GeneratorLineators
public import CatLib.TensorCategory.Module.SliceLineator

/-! # The left lineator on the triple comparison functor

Both inner balancings make the lineator on pure tensors descend. Its
coherence can be checked after fixing the second and third arguments,
where it is inherited from the two left module functors on the first input.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open BalancedBifunctor BalancedGenerators
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
universe u v

variable {k : Type*} [Field k] {C D E K : Type*} {M N P L R X Y : Type u}
    [Category* C] [Category* D] [Category* E] [Category* K]
    [Category.{v} M] [Category.{v} N] [Category.{v} P] [Category.{v} L] [Category.{v} R] [Category.{v} X] [Category.{v} Y]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory K]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction E P] [MonoidalRightAction K P]
    [MonoidalLeftAction C L] [MonoidalRightAction E L]
    [MonoidalLeftAction D R] [MonoidalRightAction K R]
    [MonoidalLeftAction C X] [MonoidalRightAction K X]
    [MonoidalLeftAction C Y] [MonoidalRightAction K Y]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory E K P]
    [BimoduleCategory C E L] [BimoduleCategory D K R] [BimoduleCategory C K X] [BimoduleCategory C K Y]
    [Abelian M] [Abelian N] [Abelian P] [Abelian L] [Abelian R] [Abelian X] [Abelian Y]
    [Linear k M] [Linear k N] [Linear k P] [Linear k L] [Linear k R] [Linear k X] [Linear k Y]
    (U : BimoduleTensorProduct.{v,u} k C D E M N L)
    (V : BimoduleTensorProduct.{v,u} k C E K L P X)
    (W : BimoduleTensorProduct.{v,u} k D E K N P R)
    (S : BimoduleTensorProduct.{v,u} k C D K M R Y)
    (rightM : ∀ d : D, rightExactLinear k M M (MonoidalRightAction.actionRight M d))
    (rightL : ∀ e : E, rightExactLinear k L L (MonoidalRightAction.actionRight L e))
    (leftX : ∀ A : C, rightExactLinear k X X (actionLeft X A))
    (leftY : ∀ A : C, rightExactLinear k Y Y (actionLeft Y A))
    (J : X ⥤ Y) (hJ : rightExactLinear k X Y J)
    (i : U.tensor.obj.tripleLeft V.tensor.obj ⋙ J ≅ W.tensor.obj.tripleRight S.tensor.obj)
    (bal₁ : ∀ d m n p,
      J.map ((V.tensor.obj.first p).map (U.tensor.obj.balance m d n).hom) ≫ i.hom.app (m,d ⊙ₗ n,p) =
      i.hom.app (m ⊙ᵣ d,n,p) ≫ (S.tensor.obj.balance m d (W.tensor.obj.toFunctor.obj (n,p))).hom ≫
        (S.tensor.obj.second m).map (W.outer.leftIso d n p).hom)
    (bal₂ : ∀ x m n p,
      J.map ((V.tensor.obj.first p).map (U.outer.rightIso m n x).inv ≫
        (V.tensor.obj.balance (U.tensor.obj.toFunctor.obj (m,n)) x p).hom) ≫ i.hom.app (m,n,x ⊙ₗ p) =
      i.hom.app (m,n ⊙ᵣ x,p) ≫ (S.tensor.obj.second m).map (W.tensor.obj.balance n x p).hom)

local notation "mn" m:max n:max => U.tensor.obj.toFunctor.obj (m,n)
local notation "np" n:max p:max => W.tensor.obj.toFunctor.obj (n,p)
local notation "lhs" m:max n:max p:max => V.tensor.obj.toFunctor.obj (mn m n,p)
local notation "line" => tripleLineator U.outer V.outer S.outer J i
local notation "Z" => BalancedGenerators.mul (BalancedGenerators.mul (single C D M) U.outer) V.outer

include rightM rightL leftX leftY hJ bal₁ bal₂

/-- Extend the proposed left lineator across the two relative products. -/
theorem exists_triple_left_iso (A : C) :
    ∃ t : J ⋙ actionLeft Y A ≅ actionLeft X A ⋙ J, ∀ m n p,
      t.hom.app (lhs m n p) = ((line) A m n p).hom := by
  have h := ((single_isDense (C := C) (D := D) (M := M) k).mul U rightM).mul V rightL
  let a (y : (M × N) × P) := (line) A y.1.1 y.1.2 y.2
  have nat : ∀ i j f, (Z).arrow i j f →
      A ⊴ₗ J.map f ≫ (a j).hom = (a i).hom ≫ J.map (A ⊴ₗ f) := by
    intro x y f hf
    cases hf with
    | first x y f hf p =>
      cases hf with
      | first m m' g hg n => exact tripleLineator_first U.outer V.outer S.outer J i A g n p
      | second m g => exact tripleLineator_middle U.outer V.outer S.outer J i A m g p
      | balance m d n =>
        have e : ((single C D M).shift U.tensor.obj m d n).hom =
            (U.tensor.obj.balance m d n).hom := by
          change (U.tensor.obj.first n).map (𝟙 _) ≫ _ = _
          rw [CategoryTheory.Functor.map_id, Category.id_comp]
          rfl
        rw [e]
        exact tripleLineator_balance₁ U.outer V.outer W.outer S.outer J i bal₁ A m d n p
    | second x g => exact tripleLineator_last U.outer V.outer S.outer J i A x.1 x.2 g
    | balance x e p => exact tripleLineator_balance₂ U.outer V.outer S.outer J i bal₂ A x.1 x.2 e p
  obtain ⟨t,ht⟩ := h.liftIso (rightExactLinear_comp k Y hJ (leftY A))
    (rightExactLinear_comp k Y (leftX A) hJ) a nat
  exact ⟨t,fun m n p => ht ((m,n),p)⟩

/-- The comparison functor is left linear and the original comparison
is left equivariant on pure tensors. -/
theorem exists_triple_left :
    ∃ l : J.LeftLinear C, letI := l; ∀ A m n p, (μₗ J A (lhs m n p) ≫ J.map (V.outer.leftIso A (mn m n) p).hom) ≫
        J.map ((V.tensor.obj.first p).map (U.outer.leftIso A m n).hom) ≫ i.hom.app (A ⊙ₗ m,n,p) =
          A ⊴ₗ i.hom.app (m,n,p) ≫ (S.outer.leftIso A m (np n p)).hom := by
  have h := ((single_isDense (C := C) (D := D) (M := M) k).mul U rightM).mul V rightL
  choose t ht using U.exists_triple_left_iso V W S rightM rightL leftX leftY J hJ i bal₁ bal₂
  let F (n : N) (p : P) := (U.outer.leftSlice n).comp (V.outer.leftSlice p)
  let H (n : N) (p : P) := S.outer.leftSlice (np n p)
  let e (n : N) (p : P) : (F n p).toFunctor ⋙ J ≅ (H n p).toFunctor :=
    NatIso.ofComponents (fun m => i.app (m,n,p)) (fun {m m'} f => triple_natural_first J i f n p)
  have r (n : N) (p : P) (A : C) (m : M) :
      (t A).hom.app ((F n p).toFunctor.obj m) ≫ J.map (μₗ (F n p).toFunctor A m) ≫
        (e n p).hom.app (A ⊙ₗ m) =
      A ⊴ₗ (e n p).hom.app m ≫ μₗ (H n p).toFunctor A m := by
    erw [ht A m n p]
    exact tripleLineator_app U.outer V.outer S.outer J i A m n p
  let l := leftLinearOfGenerators (Z).obj h.ext J hJ leftX leftY t
    (fun {_ _} f x => SliceLineator.naturality _ _ J (e x.1.2 x.2) t (r x.1.2 x.2) f x.1.1)
    (fun A B x => SliceLineator.associativity _ _ J (e x.1.2 x.2) t (r x.1.2 x.2) A B x.1.1)
    (fun x => SliceLineator.unit _ _ J (e x.1.2 x.2) t (r x.1.2 x.2) x.1.1)
  refine ⟨l, fun A m n p => ?_⟩
  rw [Category.assoc, ← J.map_comp_assoc]
  exact r n p A m

end CatLib.BimoduleTensorProduct
