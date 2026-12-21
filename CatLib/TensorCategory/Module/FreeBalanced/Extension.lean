/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:36:01 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalanced.Shift

/-! # Extension in the first argument and naturality in the second -/
@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.Free
open CategoryTheory Category Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I C M N D : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [Category* D] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    {U : I → M} {B H : BalancedBifunctor C M N D}

variable [Preadditive M] [Preadditive D]
    [∀ n, (B.first n).Additive] [∀ n, (H.first n).Additive]
    (d : SumGenerators.Free (orbit C U))
    (u : ∀ i, B.second (U i) ⟶ H.second (U i))

def lifted (n : N) : B.first n ⟶ H.first n := (d.lift (slice u n)).choose

theorem lifted_eq (i : I) (a : C) (n : N) :
    (lifted d u n).app (U i ⊙ᵣ a) = shift u i a n :=
  (d.lift (slice u n)).choose_spec i a

omit [Preadditive M] [Preadditive D] [∀ n, (B.first n).Additive] [∀ n, (H.first n).Additive] in
@[reassoc] theorem interchange (B : BalancedBifunctor C M N D)
    {m p : M} (f : m ⟶ p) {n q : N} (g : n ⟶ q) :
    (B.first n).map f ≫ (B.second p).map g = (B.second m).map g ≫ (B.first q).map f := by
  change B.toFunctor.map (f ×ₘ 𝟙 n) ≫ B.toFunctor.map (𝟙 p ×ₘ g) =
    B.toFunctor.map (𝟙 m ×ₘ g) ≫ B.toFunctor.map (f ×ₘ 𝟙 q)
  rw [← B.toFunctor.map_comp,← B.toFunctor.map_comp]
  simp

theorem lifted_nat (m : M) {n q : N} (g : n ⟶ q) :
    (B.second m).map g ≫ (lifted d u q).app m =
      (lifted d u n).app m ≫ (H.second m).map g := by
  apply d.generates.hom_ext (B.first n)
  rintro ⟨i,a⟩ f
  rw [← assoc,interchange B f g,assoc,(lifted d u q).naturality,
    ← assoc ((B.first n).map f),(lifted d u n).naturality,assoc,interchange H f g,← assoc]
  have t := shift_nat u i (𝟙 a) g
  rw [MonoidalRightAction.actionHomRight_id] at t
  change ((B.second (U i ⊙ᵣ a)).map g ≫ (lifted d u q).app (U i ⊙ᵣ a)) ≫ _ =
    (lifted d u n).app (U i ⊙ᵣ a) ≫ _ ≫ _
  rw [lifted_eq,lifted_eq,← assoc]
  exact congrArg (· ≫ (H.first q).map f) t

def transformation : B.toFunctor ⟶ H.toFunctor where
  app p := (lifted d u p.2).app p.1
  naturality := by
    rintro ⟨m,n⟩ ⟨p,q⟩ ⟨f,g⟩
    have e (R : BalancedBifunctor C M N D) :
        R.toFunctor.map (f ×ₘ g) = (R.first n).map f ≫ (R.second p).map g := by
      change _ = R.toFunctor.map (f ×ₘ 𝟙 n) ≫ R.toFunctor.map (𝟙 p ×ₘ g)
      rw [← R.toFunctor.map_comp]
      simp
    change B.toFunctor.map (f ×ₘ g) ≫ (lifted d u q).app p =
      (lifted d u n).app m ≫ H.toFunctor.map (f ×ₘ g)
    rw [e,e H,assoc,lifted_nat,← assoc,NatTrans.naturality,assoc]

end CatLib.BalancedBifunctor.Free
