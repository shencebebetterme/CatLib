/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:36:43 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalanced.Extension

/-! # The extension is balanced -/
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

theorem on_orbit (i : I) (a b : C) (n : N) :
    (B.balance (U i ⊙ᵣ a) b n).hom ≫ (lifted d u (b ⊙ₗ n)).app (U i ⊙ᵣ a) =
      (lifted d u n).app ((U i ⊙ᵣ a) ⊙ᵣ b) ≫ (H.balance (U i ⊙ᵣ a) b n).hom := by
  rw [lifted_eq,shift_assoc,← lifted_eq d]
  erw [← assoc ((B.first n).map (αᵣ (U i) a b).inv),NatTrans.naturality,
    assoc,← (H.first n).map_comp_assoc,Iso.inv_hom_id,(H.first n).map_id,id_comp]

omit [Preadditive M] [Preadditive D] [∀ n, (B.first n).Additive] [∀ n, (H.first n).Additive] in
theorem first_balance (B : BalancedBifunctor C M N D)
    {m p : M} (f : m ⟶ p) (b : C) (n : N) :
    (B.first n).map (f ⊵ᵣ b) ≫ (B.balance p b n).hom =
      (B.balance m b n).hom ≫ (B.first (b ⊙ₗ n)).map f := by
  simpa using! B.naturality f (𝟙 b) (𝟙 n)

variable [∀ b : C, (MonoidalRightAction.actionRight M b).Additive]

theorem comm (m : M) (b : C) (n : N) :
    (B.balance m b n).hom ≫ (lifted d u (b ⊙ₗ n)).app m =
      (lifted d u n).app (m ⊙ᵣ b) ≫ (H.balance m b n).hom := by
  apply d.generates.hom_ext (MonoidalRightAction.actionRight M b ⋙ B.first n)
  rintro ⟨i,a⟩ f
  rw [CategoryTheory.Functor.comp_map]
  change (B.first n).map (f ⊵ᵣ b) ≫ _ = (B.first n).map (f ⊵ᵣ b) ≫ _
  rw [← assoc,first_balance,assoc,NatTrans.naturality,← assoc,
    ← assoc ((B.first n).map _),NatTrans.naturality,assoc ((lifted d u n).app _),first_balance]
  erw [on_orbit,assoc]
  rfl

def extend : B ⟶ H := ⟨transformation d u,comm d u⟩

theorem at_one (i : I) (n : N) :
    (extend d u).hom.app (U i,n) = (u i).app n := by
  apply (cancel_epi ((B.first n).map (ρᵣ[C] (U i)).hom)).mp
  change (B.first n).map _ ≫ (lifted d u n).app (U i) = _
  rw [NatTrans.naturality,lifted_eq,shift,assoc,assoc]
  erw [← H.unit (U i) n,Iso.inv_hom_id_assoc,← B.unit (U i) n,assoc,
    (u i).naturality (λₗ[C] n).hom]
  rfl

end CatLib.BalancedBifunctor.Free
