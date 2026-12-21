/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:52:23 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalanced.Comparison

/-! # Gluing balanced comparisons over a decomposition -/
@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory Category Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C M N P D : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [Category* P] [Category* D] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    {T : BalancedBifunctor C M N P} {L : ObjectProperty M} {Q : ObjectProperty P}

namespace Splitting
variable {I : Type*} [Abelian M] {A : I → Topologizing M} (d : Topologizing.Decomposition A)
    [Preadditive D] {B H : BalancedBifunctor C M N D}
    [∀ n, (B.first n).Additive] [∀ n, (H.first n).Additive]
    [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
    (e : ∀ n, B.first n ≅ H.first n)
    (nat : ∀ ⦃i m⦄, (A i).obj m → ∀ ⦃n q : N⦄ (g : n ⟶ q),
      (B.second m).map g ≫ (e q).hom.app m = (e n).hom.app m ≫ (H.second m).map g)
    (bal : ∀ ⦃i m⦄, (A i).obj m → ∀ c n,
      (B.balance m c n).hom ≫ (e (c ⊙ₗ n)).hom.app m =
        (e n).hom.app (m ⊙ᵣ c) ≫ (H.balance m c n).hom)

include d nat in
omit [∀ n, (H.first n).Additive] [∀ c : C, (MonoidalRightAction.actionRight M c).Additive] in
theorem glue_natural (m : M) {n q : N} (g : n ⟶ q) :
    (B.second m).map g ≫ (e q).hom.app m = (e n).hom.app m ≫ (H.second m).map g := by
  apply d.hom_ext (F := B.first n)
  intro i X a f
  rw [← Category.assoc,Free.interchange B f g,Category.assoc,(e q).hom.naturality,
    ← Category.assoc ((B.first n).map f),(e n).hom.naturality,Category.assoc,
    Free.interchange H f g,← Category.assoc,nat a,Category.assoc]

include d bal in
omit [∀ n, (H.first n).Additive] in
theorem glue_balance (m : M) (c : C) (n : N) :
    (B.balance m c n).hom ≫ (e (c ⊙ₗ n)).hom.app m =
      (e n).hom.app (m ⊙ᵣ c) ≫ (H.balance m c n).hom := by
  apply d.hom_ext (F := MonoidalRightAction.actionRight M c ⋙ B.first n)
  intro i X a f
  change (B.first n).map (f ⊵ᵣ c) ≫ _ = (B.first n).map (f ⊵ᵣ c) ≫ _
  rw [← Category.assoc,Free.first_balance,Category.assoc,NatTrans.naturality,← Category.assoc,
    ← Category.assoc ((B.first n).map _),NatTrans.naturality,Category.assoc ((e n).hom.app _),
    Free.first_balance,bal a,Category.assoc]

include d nat bal in
omit [∀ n, (H.first n).Additive] in
theorem exists_glue : Nonempty (B ≅ H) := by
  let u : B.toFunctor ≅ H.toFunctor := NatIso.ofComponents (fun p => (e p.2).app p.1) (by
    rintro ⟨m,n⟩ ⟨p,q⟩ ⟨f,g⟩
    have w (R : BalancedBifunctor C M N D) :
        R.toFunctor.map (f ×ₘ g) = (R.first n).map f ≫ (R.second p).map g := by
      change _ = R.toFunctor.map (f ×ₘ 𝟙 n) ≫ R.toFunctor.map (𝟙 p ×ₘ g)
      rw [← R.toFunctor.map_comp]
      simp
    change B.toFunctor.map (f ×ₘ g) ≫ (e q).hom.app p =
      (e n).hom.app m ≫ H.toFunctor.map (f ×ₘ g)
    rw [w,w H,Category.assoc,glue_natural d e nat,← Category.assoc,NatTrans.naturality,Category.assoc])
  exact ⟨isoMk u (glue_balance d e bal)⟩

end Splitting
end CatLib.BalancedBifunctor
