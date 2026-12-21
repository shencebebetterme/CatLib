/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:50:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalanced.Splitting

/-! # Compatibility of the local comparison with morphisms and balancing -/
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
variable (s : Splitting T L Q) {m p : M} (a : L m) (b : L p)
    (B : BalancedBifunctor C M N D)

@[reassoc] theorem local_natural (f : m ⟶ p) {n q : N} (g : n ⟶ q) :
    B.toFunctor.map (f ×ₘ g) ≫ (s.localIso b B q).hom =
      (s.localIso a B n).hom ≫ (B.second s.U).map
        (s.R.map (Q.homMk (T.toFunctor.map (f ×ₘ g)))) := by
  let h : (⟨m,a⟩ : L.FullSubcategory) ⟶ ⟨p,b⟩ := L.homMk f
  have z : f ≫ s.z.hom.app ⟨p,b⟩ = s.z.hom.app ⟨m,a⟩ ≫ (s.U ⊴ᵣ s.S.map h) :=
    s.z.hom.naturality h
  have t := B.naturality (𝟙 s.U) (s.S.map h) g
  rw [MonoidalRightAction.id_actionHom] at t
  have e : B.toFunctor.map (f ×ₘ g) ≫ (B.first q).map (s.z.hom.app ⟨p,b⟩) =
      (B.first n).map (s.z.hom.app ⟨m,a⟩) ≫ B.toFunctor.map ((s.U ⊴ᵣ s.S.map h) ×ₘ g) := by
    change _ ≫ B.toFunctor.map (_ ×ₘ 𝟙 q) = B.toFunctor.map (_ ×ₘ 𝟙 n) ≫ _
    rw [← B.toFunctor.map_comp,← B.toFunctor.map_comp]
    simp [z]
  simp only [localIso,Iso.trans_hom,Functor.mapIso_hom, Iso.app_hom,Category.assoc]
  rw [← Category.assoc,e,Category.assoc,reassoc_of% t]
  erw [← (B.second s.U).map_comp,← (B.second s.U).map_comp,s.natural]

theorem local_balance (c : C) (n : N) :
    (B.balance m c n).hom ≫ (s.localIso a B (c ⊙ₗ n)).hom =
      (s.localIso (s.closed a c) B n).hom ≫
        (B.second s.U).map (s.R.map (Q.homMk (T.balance m c n).hom)) := by
  have t := B.naturality (𝟙 s.U) (s.τ a c).hom (𝟙 n)
  rw [MonoidalRightAction.id_actionHom,MonoidalLeftAction.actionHom_id] at t
  simp only [localIso,Iso.trans_hom,Functor.mapIso_hom,Iso.app_hom,Category.assoc]
  rw [← (B.second s.U).map_comp,s.assoc a c n,(B.second s.U).map_comp,(B.second s.U).map_comp,
    ← Category.assoc,← Free.first_balance,← s.z_tensor a c,(B.first n).map_comp,(B.first n).map_comp]
  simp only [Category.assoc]
  erw [reassoc_of% B.associativity,reassoc_of% t]
  rfl

end Splitting
end CatLib.BalancedBifunctor
