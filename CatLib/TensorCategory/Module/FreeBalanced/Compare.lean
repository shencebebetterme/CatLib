/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:37:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalanced.Balance

/-! # Balanced transformations are determined by their values at free generators -/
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

include d
omit [∀ n, (H.first n).Additive] in
theorem ext {v w : B ⟶ H} (e : ∀ i n, v.hom.app (U i,n) = w.hom.app (U i,n)) : v = w := by
  apply BalancedBifunctor.Hom.ext
  ext ⟨m,n⟩
  let f (z : B ⟶ H) : B.first n ⟶ H.first n :=
    Functor.whiskerLeft (Prod.sectL M n) z.hom
  have t : f v = f w := by
    apply d.ext
    intro i a
    change v.hom.app (U i ⊙ᵣ a,n) = w.hom.app (U i ⊙ᵣ a,n)
    apply (cancel_mono (H.balance (U i) a n).hom).mp
    rw [← v.comm,← w.comm,e]
  exact NatTrans.congr_app t m

variable [∀ b : C, (MonoidalRightAction.actionRight M b).Additive]

def iso (a : ∀ i, B.second (U i) ≅ H.second (U i)) : B ≅ H where
  hom := extend d (fun i => (a i).hom)
  inv := extend d (fun i => (a i).inv)
  hom_inv_id := by
    apply ext d
    intro i n
    change (extend d _).hom.app (U i,n) ≫ (extend d _).hom.app (U i,n) = 𝟙 _
    rw [at_one,at_one]
    exact (a i).hom_inv_id_app n
  inv_hom_id := by
    apply ext d
    intro i n
    change (extend d _).hom.app (U i,n) ≫ (extend d _).hom.app (U i,n) = 𝟙 _
    rw [at_one,at_one]
    exact (a i).inv_hom_id_app n

end CatLib.BalancedBifunctor.Free
