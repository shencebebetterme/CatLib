/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:04:41 +08:00
-/
module

public import CatLib.TensorCategory.Extension.UnitTranslations
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Monoidal maps of balanced translations -/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation.BalancedMove
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {H K : Type*} [Category* H] [Category* K] [MonoidalCategory H] [MonoidalCategory K]
    (d : (ofMonoidal H).BalancedMove) (D : (ofMonoidal K).BalancedMove)
    [∀ X Y, IsIso (d.l X Y)] [∀ X Y, IsIso (D.l X Y)]
    {J : H} {J' : K} (v : d.L.obj (𝟙_ H) ≅ J) (v' : D.L.obj (𝟙_ K) ≅ J')
    (F : H ⥤ K) [F.Monoidal]
    (s : ∀ x : H, D.L.obj (F.obj x) ≅ F.obj (d.L.obj x))
    (n : ∀ {x y : H} (f : x ⟶ y), D.L.map (F.map f) ≫ (s y).hom =
      (s x).hom ≫ F.map (d.L.map f))
    (h : ∀ x y : H, (s (x ⊗ y)).hom ≫ F.map (d.l x y) ≫ δ F (d.L.obj x) y =
      D.L.map (δ F x y) ≫ D.l (F.obj x) (F.obj y) ≫ (s x).hom ▷ F.obj y)
local notation "U" => 𝟙_ H
local notation "V" => 𝟙_ K

include n h in
theorem leftIso_map (x : H) :
    (s x).hom ≫ F.map (d.leftIso v x).hom ≫ δ F J x =
      (D.leftIso v' (F.obj x)).hom ≫
        (v'.inv ≫ D.L.map (ε F) ≫ (s (U)).hom ≫ F.map v.hom) ▷ F.obj x := by
  have g : D.l (V) (F.obj x) ≫ D.L.map (ε F) ▷ F.obj x =
      D.L.map (ε F ▷ F.obj x) ≫ D.l (F.obj (U)) (F.obj x) := by
    simpa only [ofMonoidal,TensorReassociation.right,tensorHom_id] using D.l_first (ε F) (F.obj x)
  change _ ≫ F.map (d.L.map (λ_ x).inv ≫ d.l (U) x ≫ v.hom ▷ x) ≫ _ =
    (D.L.map (λ_ (F.obj x)).inv ≫ D.l (V) (F.obj x) ≫ v'.hom ▷ F.obj x) ≫ _
  rw [F.map_comp,F.map_comp,Category.assoc,Category.assoc,← δ_natural_left,
    ← reassoc_of% n,reassoc_of% h,← D.L.map_comp_assoc,
    ← Functor.LaxMonoidal.left_unitality_inv,Category.assoc,Category.assoc,μ_δ,Category.comp_id,
    D.L.map_comp,Category.assoc,← reassoc_of% g]
  simp only [comp_whiskerRight,Category.assoc,← comp_whiskerRight_assoc v'.hom,
    Iso.hom_inv_id,id_whiskerRight,Category.id_comp]

end CatLib.TensorReassociation.BalancedMove
