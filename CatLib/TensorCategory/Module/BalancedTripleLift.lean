/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:40:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedTriple

/-! # Descent for right-associated triples

A transformation on `S(m,W(n,p))` descends through `W` and then through
`S` when it commutes with the two middle balancing arrows. In particular
one may use a different linear abelian target from the product category.
See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u v

namespace BalancedBifunctor
variable {D M N P A : Type*} [Category* D] [MonoidalCategory D] [Category* M] [Category* N]
    [Category* P] [Category* A] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    (B : BalancedBifunctor D M N P) {F G : P ⥤ A}

/-- A morphism in the first variable gives a transformation `B(m,−) ⟶ B(m',−)`. -/
def secondMap {m m' : M} (f : m ⟶ m') : B.second m ⟶ B.second m' where
  app n := (B.first n).map f
  naturality n n' g := by
    change B.toFunctor.map (𝟙 _ ×ₘ g) ≫ B.toFunctor.map (f ×ₘ 𝟙 _) =
      B.toFunctor.map (f ×ₘ 𝟙 _) ≫ B.toFunctor.map (𝟙 _ ×ₘ g)
    rw [← B.toFunctor.map_comp, ← B.toFunctor.map_comp]
    exact congrArg B.toFunctor.map (CategoryTheory.Prod.hom_ext (by simp) (by simp))

/-- The natural balancing `B(m · d,−) ⟶ B(m,d · −)`. -/
def balanceSecondMap (m : M) (d : D) :
    B.second (m ⊙ᵣ d) ⟶ MonoidalLeftAction.actionLeft N d ⋙ B.second m where
  app n := (B.balance m d n).hom
  naturality n n' f := by
    simpa using B.naturality (𝟙 m) (𝟙 d) f

/-- Assemble balanced restrictions using the slices `B(m,−)`. -/
def homOfSecond (s : ∀ m, B.second m ⋙ F ⟶ B.second m ⋙ G)
    (nat : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      F.map ((B.first n).map f) ≫ (s m').app n = (s m).app n ≫ G.map ((B.first n).map f))
    (bal : ∀ m d n, F.map (B.balance m d n).hom ≫ (s m).app (d ⊙ₗ n) =
      (s (m ⊙ᵣ d)).app n ≫ G.map (B.balance m d n).hom) :
    B.postcompose F ⟶ B.postcompose G where
  hom := {
    app p := (s p.1).app p.2
    naturality := by
      rintro ⟨m,n⟩ ⟨m',n'⟩ f
      have e : B.toFunctor.map f = (B.second m).map f.2 ≫ (B.first n').map f.1 := by
        change B.toFunctor.map f = B.toFunctor.map (𝟙 _ ×ₘ f.2) ≫ B.toFunctor.map (f.1 ×ₘ 𝟙 _)
        rw [← B.toFunctor.map_comp]
        exact congrArg B.toFunctor.map (CategoryTheory.Prod.hom_ext (by simp) (by simp))
      change F.map (B.toFunctor.map f) ≫ (s m').app n' = (s m).app n ≫ G.map (B.toFunctor.map f)
      rw [e, F.map_comp, G.map_comp, Category.assoc, nat, ← Category.assoc,
        ← Category.assoc ((s m).app n)]
      exact congrArg (· ≫ _) ((s m).naturality f.2) }
  comm := bal

end BalancedBifunctor

namespace RelativeDeligneTensorProduct
variable {k : Type*} [Field k] {C M N : Type*} {P A : Type u}
    [Category* C] [MonoidalCategory C] [Category* M] [Category* N] [Category.{v} P] [Category.{v} A]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    [Abelian M] [Abelian N] [Abelian P] [Abelian A] [Linear k M] [Linear k N] [Linear k P] [Linear k A]
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
    {F G : P ⥤ A} (hF : rightExactLinear k P A F) (hG : rightExactLinear k P A G)
include hF hG

/-- Right-exact linear functors are tested by pure tensors. -/
theorem ext_of_rightExact {s t : F ⟶ G}
    (h : ∀ m n, s.app (T.tensor.obj.toFunctor.obj (m,n)) = t.app (T.tensor.obj.toFunctor.obj (m,n))) :
    s = t := by
  let : PreservesFiniteColimits F := hF.1
  let : PreservesFiniteColimits G := hG.1
  let : F.Linear k := hF.2
  let : G.Linear k := hG.2
  exact T.natTrans_ext h

/-- Lift a balanced transformation with explicit right-exactness proofs. -/
theorem lift_of_rightExact (a : T.tensor.obj.postcompose F ⟶ T.tensor.obj.postcompose G) :
    ∃ s : F ⟶ G, ∀ m n, s.app (T.tensor.obj.toFunctor.obj (m,n)) = a.hom.app (m,n) := by
  let : PreservesFiniteColimits F := hF.1
  let : PreservesFiniteColimits G := hG.1
  let : F.Linear k := hF.2
  let : G.Linear k := hG.2
  exact T.exists_natTrans_of_restriction a

end RelativeDeligneTensorProduct

namespace BimoduleTensorProduct
variable {k : Type*} [Field k] {C D E K M N P : Type*} {R X A : Type u}
    [Category* C] [Category* D] [Category* E] [Category* K]
    [Category* M] [Category* N] [Category* P] [Category.{v} R] [Category.{v} X] [Category.{v} A]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory K]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction E P] [MonoidalRightAction K P]
    [MonoidalLeftAction D R] [MonoidalRightAction K R]
    [MonoidalLeftAction C X] [MonoidalRightAction K X]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory E K P]
    [BimoduleCategory D K R] [BimoduleCategory C K X]
    [Abelian M] [Abelian N] [Abelian P] [Abelian R] [Abelian X] [Abelian A]
    [Linear k M] [Linear k N] [Linear k P] [Linear k R] [Linear k X] [Linear k A]
    (W : BimoduleTensorProduct.{v,u} k D E K N P R)
    (S : BimoduleTensorProduct.{v,u} k C D K M R X)
    (left : ∀ d : D, rightExactLinear k R R (MonoidalLeftAction.actionLeft R d))
    {F G : X ⥤ A} (hF : rightExactLinear k X A F) (hG : rightExactLinear k X A G)

local notation "w" => W.tensor.obj
local notation "pairS" => S.tensor.obj
local notation "np" n:max p:max => W.tensor.obj.toFunctor.obj (n,p)
local notation "L" d:max => MonoidalLeftAction.actionLeft R d

include left hF hG in
/-- A transformation on `S(m,W(n,p))` compatible with both balancing
moves comes from a transformation on the product category. -/
theorem lift_tripleRight
    (a : (w).tripleRight (pairS) ⋙ F ⟶ (w).tripleRight (pairS) ⋙ G)
    (bal₁ : ∀ d m n p, let f := ((pairS).balance m d (np n p)).hom ≫
        ((pairS).second m).map (W.outer.leftIso d n p).hom
      F.map f ≫ a.app (m,d ⊙ₗ n,p) = a.app (m ⊙ᵣ d,n,p) ≫ G.map f)
    (bal₂ : ∀ e m n p, let f := ((pairS).second m).map ((w).balance n e p).hom
      F.map f ≫ a.app (m,n,e ⊙ₗ p) = a.app (m,n ⊙ᵣ e,p) ≫ G.map f) :
    ∃ t : F ⟶ G, ∀ m n p, t.app ((pairS).toFunctor.obj (m,np n p)) = a.app (m,n,p) := by
  have slice (m : M) : ∃ b : (pairS).second m ⋙ F ⟶ (pairS).second m ⋙ G,
      ∀ n p, b.app (np n p) = a.app (m,n,p) := by
    let z : (w).postcompose ((pairS).second m ⋙ F) ⟶ (w).postcompose ((pairS).second m ⋙ G) :=
      ⟨⟨fun i => a.app (m,i), fun i j f => a.naturality (𝟙 m ×ₘ f)⟩, fun n e p => bal₂ e m n p⟩
    exact W.toRelativeDeligneTensorProduct.lift_of_rightExact
      (rightExactLinear_comp k A (F := (pairS).second m) (S.tensor.property.2 m) hF)
      (rightExactLinear_comp k A (F := (pairS).second m) (S.tensor.property.2 m) hG) z
  choose b hb using slice
  have nat {m m' : M} (f : m ⟶ m') (r : R) :
      F.map (((pairS).first r).map f) ≫ (b m').app r = (b m).app r ≫ G.map (((pairS).first r).map f) := by
    have t := W.toRelativeDeligneTensorProduct.ext_of_rightExact
      (rightExactLinear_comp k A (F := (pairS).second m) (S.tensor.property.2 m) hF)
      (rightExactLinear_comp k A (F := (pairS).second m') (S.tensor.property.2 m') hG)
      (s := Functor.whiskerRight ((pairS).secondMap f) F ≫ b m')
      (t := b m ≫ Functor.whiskerRight ((pairS).secondMap f) G) (fun n p => by
        change F.map (((pairS).first (np n p)).map f) ≫ (b m').app (np n p) =
          (b m).app (np n p) ≫ G.map (((pairS).first (np n p)).map f)
        rw [hb, hb]
        have w' := a.naturality (f ×ₘ 𝟙 (n,p))
        change F.map ((pairS).toFunctor.map (f ×ₘ (w).toFunctor.map (𝟙 (n,p)))) ≫ _ =
          _ ≫ G.map ((pairS).toFunctor.map (f ×ₘ (w).toFunctor.map (𝟙 (n,p)))) at w'
        rw [(w).toFunctor.map_id] at w'
        exact w')
    exact NatTrans.congr_app t r
  have bal (m : M) (d : D) (r : R) :
      F.map ((pairS).balance m d r).hom ≫ (b m).app (d ⊙ₗ r) =
        (b (m ⊙ᵣ d)).app r ≫ G.map ((pairS).balance m d r).hom := by
    have t : Functor.whiskerRight ((pairS).balanceSecondMap m d) F ≫ Functor.whiskerLeft (L d) (b m) =
        b (m ⊙ᵣ d) ≫ Functor.whiskerRight ((pairS).balanceSecondMap m d) G := by
      apply W.toRelativeDeligneTensorProduct.ext_of_rightExact
        (rightExactLinear_comp k A (F := (pairS).second (m ⊙ᵣ d)) (S.tensor.property.2 _) hF)
        (rightExactLinear_comp k A (F := L d) (left d)
          (rightExactLinear_comp k A (F := (pairS).second m) (S.tensor.property.2 m) hG))
      intro n p
      let u := (W.outer.leftIso d n p).hom
      let v := ((pairS).balance m d (np n p)).hom
      change F.map v ≫ (b m).app (d ⊙ₗ (np n p)) = (b (m ⊙ᵣ d)).app (np n p) ≫ G.map v
      have y : F.map (((pairS).second m).map u) ≫ (b m).app (np (d ⊙ₗ n) p) =
          (b m).app (d ⊙ₗ (np n p)) ≫ G.map (((pairS).second m).map u) := (b m).naturality u
      apply (cancel_mono (G.map (((pairS).second m).map u))).mp
      rw [Category.assoc, ← y, ← Category.assoc, ← F.map_comp, Category.assoc, ← G.map_comp, hb, hb]
      exact bal₁ d m n p
    exact NatTrans.congr_app t r
  obtain ⟨t,ht⟩ := S.toRelativeDeligneTensorProduct.lift_of_rightExact hF hG
    ((pairS).homOfSecond b nat bal)
  exact ⟨t, fun m n p => (ht m (np n p)).trans (hb m n p)⟩

end BimoduleTensorProduct
end CatLib
