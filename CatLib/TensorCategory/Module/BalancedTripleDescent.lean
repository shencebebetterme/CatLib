/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:42:51 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedTripleLift

/-! # Fully faithful restriction from a balanced comparison of triple products

Let `J` carry the left-associated triple product to the right-associated
one, compatibly with both balances. A transformation on `J ⋙ F` first
restricts to the left-associated triples, then moves across the comparison,
then descends through the right-associated product. The resulting extension
is unique since the left-associated triples detect transformations.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
universe u v

namespace TripleComparison
variable {I X Y A : Type*} [Category* I] [Category* X] [Category* Y] [Category* A]
    {H : I ⥤ X} {H' : I ⥤ Y} {J : X ⥤ Y} {F G : Y ⥤ A} (e : H ⋙ J ≅ H') (a : J ⋙ F ⟶ J ⋙ G)

/-- Conjugate a transformation by the comparison `H ⋙ J ≅ H'`. -/
def transport : H' ⋙ F ⟶ H' ⋙ G :=
  Functor.whiskerRight e.inv F ≫ Functor.whiskerLeft H a ≫ Functor.whiskerRight e.hom G

@[reassoc] theorem transport_app (i : I) :
    F.map (e.hom.app i) ≫ (transport e a).app i = a.app (H.obj i) ≫ G.map (e.hom.app i) := by
  change _ ≫ F.map (e.inv.app i) ≫ _ = _
  rw [← Category.assoc, ← F.map_comp, Iso.hom_inv_id_app, F.map_id, Category.id_comp]
  rfl

/-- Any extra arrow respected by the comparison, such as a balancing,
is respected by the transported transformation. -/
theorem transport_comm {i j : I} (f : H.obj i ⟶ H.obj j) (g : H'.obj i ⟶ H'.obj j)
    (h : J.map f ≫ e.hom.app j = e.hom.app i ≫ g) :
    F.map g ≫ (transport e a).app j = (transport e a).app i ≫ G.map g := by
  have nat : F.map (J.map f) ≫ a.app (H.obj j) = a.app (H.obj i) ≫ G.map (J.map f) :=
    a.naturality f
  apply (cancel_epi (F.map (e.hom.app i))).mp
  rw [← Category.assoc, ← F.map_comp, ← h, F.map_comp, Category.assoc, transport_app,
    ← Category.assoc, nat, Category.assoc, ← G.map_comp, h, G.map_comp, transport_app_assoc]

theorem eq_of_transport (t : F ⟶ G) (i : I)
    (h : t.app (H'.obj i) = (transport e a).app i) :
    (Functor.whiskerLeft J t).app (H.obj i) = a.app (H.obj i) := by
  apply (cancel_mono (G.map (e.hom.app i))).mp
  exact ((t.naturality (e.hom.app i)).symm.trans (congrArg (F.map (e.hom.app i) ≫ ·) h)).trans
    (transport_app e a i)

end TripleComparison

namespace BimoduleTensorProduct
variable {k : Type*} [Field k] {C D E K M N P : Type*} {L R X Y A : Type u}
    [Category* C] [Category* D] [Category* E] [Category* K]
    [Category* M] [Category* N] [Category* P] [Category.{v} L] [Category.{v} R] [Category.{v} X] [Category.{v} Y] [Category.{v} A]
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
    [Abelian M] [Abelian N] [Abelian P] [Abelian L] [Abelian R] [Abelian X] [Abelian Y] [Abelian A]
    [Linear k M] [Linear k N] [Linear k P] [Linear k L] [Linear k R] [Linear k X] [Linear k Y] [Linear k A]
    (U : BimoduleTensorProduct.{v,u} k C D E M N L)
    (V : BimoduleTensorProduct.{v,u} k C E K L P X)
    (W : BimoduleTensorProduct.{v,u} k D E K N P R)
    (S : BimoduleTensorProduct.{v,u} k C D K M R Y)
    (left : ∀ d : D, rightExactLinear k R R (MonoidalLeftAction.actionLeft R d))
    {F G : Y ⥤ A} (hF : rightExactLinear k Y A F) (hG : rightExactLinear k Y A G)

local notation "pairU" => U.tensor.obj
local notation "pairV" => V.tensor.obj
local notation "w" => W.tensor.obj
local notation "pairS" => S.tensor.obj

local notation "np" n:max p:max => W.tensor.obj.toFunctor.obj (n,p)
local notation "mn" m:max n:max => U.tensor.obj.toFunctor.obj (m,n)

/-- Transformations between right-exact functors agree if they agree on
all `V(U(m,n),p)`. No right-exactness of the actions is needed for detection. -/
theorem tripleLeft_ext {F G : X ⥤ A} (f : rightExactLinear k X A F) (g : rightExactLinear k X A G)
    {a b : F ⟶ G} (h : ∀ m n p,
      a.app ((pairV).toFunctor.obj (mn m n,p)) = b.app ((pairV).toFunctor.obj (mn m n,p))) :
    a = b := by
  apply V.toRelativeDeligneTensorProduct.ext_of_rightExact f g
  intro l p
  have eq := U.toRelativeDeligneTensorProduct.ext_of_rightExact
    (rightExactLinear_comp k A (F := (pairV).first p) (V.tensor.property.1 p) f)
    (rightExactLinear_comp k A (F := (pairV).first p) (V.tensor.property.1 p) g)
    (s := Functor.whiskerLeft ((pairV).first p) a) (t := Functor.whiskerLeft ((pairV).first p) b)
    (fun m n => h m n p)
  exact NatTrans.congr_app eq l

include left in
/-- If `J` intertwines the two iterated product functors and their two
balancings, then restriction along `J` is fully faithful on right-exact
linear functors. The outer actions play no role in this step. -/
theorem existsUnique_of_triple
    (J : X ⥤ Y) (hJ : rightExactLinear k X Y J)
    (e : (pairU).tripleLeft (pairV) ⋙ J ≅ (w).tripleRight (pairS))
    (bal₁ : ∀ d m n p,
      J.map (((pairV).first p).map ((pairU).balance m d n).hom) ≫ e.hom.app (m,d ⊙ₗ n,p) =
        e.hom.app (m ⊙ᵣ d,n,p) ≫ ((pairS).balance m d (np n p)).hom ≫
          ((pairS).second m).map (W.outer.leftIso d n p).hom)
    (bal₂ : ∀ x m n p,
      J.map (((pairV).first p).map (U.outer.rightIso m n x).inv ≫
        ((pairV).balance (mn m n) x p).hom) ≫ e.hom.app (m,n,x ⊙ₗ p) =
      e.hom.app (m,n ⊙ᵣ x,p) ≫ ((pairS).second m).map ((w).balance n x p).hom)
    {F G : Y ⥤ A} (hF : rightExactLinear k Y A F) (hG : rightExactLinear k Y A G)
    (a : J ⋙ F ⟶ J ⋙ G) : ∃! t : F ⟶ G, Functor.whiskerLeft J t = a := by
  obtain ⟨t,ht⟩ := W.lift_tripleRight S left hF hG (TripleComparison.transport e a)
    (fun d m n p => TripleComparison.transport_comm e a
      (i := (m ⊙ᵣ d,n,p)) (j := (m,d ⊙ₗ n,p)) _ _ (bal₁ d m n p))
    (fun x m n p => TripleComparison.transport_comm e a
      (i := (m,n ⊙ᵣ x,p)) (j := (m,n,x ⊙ₗ p)) _ _ (bal₂ x m n p))
  have eq : Functor.whiskerLeft J t = a :=
    U.tripleLeft_ext V (rightExactLinear_comp k A hJ hF) (rightExactLinear_comp k A hJ hG)
      (fun m n p => TripleComparison.eq_of_transport e a t (m,n,p) (ht m n p))
  refine ⟨t,eq,fun r hr => ?_⟩
  apply S.toRelativeDeligneTensorProduct.ext_of_rightExact hF hG
  intro m y
  have e' := W.toRelativeDeligneTensorProduct.ext_of_rightExact
    (rightExactLinear_comp k A (F := (pairS).second m) (S.tensor.property.2 m) hF)
    (rightExactLinear_comp k A (F := (pairS).second m) (S.tensor.property.2 m) hG)
    (s := Functor.whiskerLeft ((pairS).second m) r) (t := Functor.whiskerLeft ((pairS).second m) t)
    (fun n p => by
      let i := (m,n,p)
      change r.app (((w).tripleRight (pairS)).obj i) = t.app (((w).tripleRight (pairS)).obj i)
      apply (cancel_epi (F.map (e.hom.app i))).mp
      rw [r.naturality, t.naturality]
      exact congrArg (· ≫ _) (NatTrans.congr_app (hr.trans eq.symm) (((pairU).tripleLeft (pairV)).obj i)))
  exact NatTrans.congr_app e' y

end BimoduleTensorProduct
end CatLib
