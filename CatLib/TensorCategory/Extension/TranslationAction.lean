/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:10:47 +08:00
-/
module

public import CatLib.TensorCategory.Extension.TranslationChange

/-! # Coherence of the left translation comparison -/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation.BalancedMove
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {H K : Type*} [Category* H] [Category* K] [MonoidalCategory H] [MonoidalCategory K]
    (F : H ⥤ K) [F.Monoidal]
    (d g p : (ofMonoidal H).BalancedMove) (D G P : (ofMonoidal K).BalancedMove)
    [∀ X Y, IsIso (d.l X Y)] [∀ X Y, IsIso (g.l X Y)] [∀ X Y, IsIso (p.l X Y)]
    [∀ X Y, IsIso (D.l X Y)] [∀ X Y, IsIso (G.l X Y)] [∀ X Y, IsIso (P.l X Y)]
    {A B C : H} {A' B' C' : K}
    (v : d.L.obj (𝟙_ H) ≅ A) (w : g.L.obj (𝟙_ H) ≅ B) (u : p.L.obj (𝟙_ H) ≅ C)
    (V : D.L.obj (𝟙_ K) ≅ A') (W : G.L.obj (𝟙_ K) ≅ B') (U : P.L.obj (𝟙_ K) ≅ C')
    (i : A' ≅ F.obj A) (j : B' ≅ F.obj B) (k : C' ≅ F.obj C)

local notation "s" => changeLeft d D v V F i
local notation "t" => changeLeft g G w W F j
local notation "r" => changeLeft p P u U F k

theorem changeLeft_map (f : A ⟶ B) (f' : A' ⟶ B') (hf : f' ≫ j.hom = i.hom ≫ F.map f)
    (l : ∀ x, d.L.obj x ⟶ g.L.obj x) (l' : ∀ x, D.L.obj x ⟶ G.L.obj x)
    (a : ∀ x, l x ≫ (g.leftIso w x).hom = (d.leftIso v x).hom ≫ f ▷ x)
    (b : ∀ x, l' x ≫ (G.leftIso W x).hom = (D.leftIso V x).hom ≫ f' ▷ x)
    (x : H) : l' (F.obj x) ≫ ((t) x).hom = ((s) x).hom ≫ F.map (l x) := by
  apply (cancel_mono (F.map (g.leftIso w x).hom)).mp
  rw [Category.assoc,changeLeft_eq,reassoc_of% b,← comp_whiskerRight_assoc,hf,
    comp_whiskerRight,Category.assoc,μ_natural_left,Category.assoc,← F.map_comp,a,F.map_comp,
    changeLeft_eq_assoc]

variable (m : A ⊗ B ⟶ C) (n : A' ⊗ B' ⟶ C')
    (h : n ≫ k.hom = (i.hom ⊗ₘ j.hom) ≫ μ F A B ≫ F.map m)

include h in
private theorem nested (x : H) :
    A' ◁ (j.hom ▷ F.obj x ≫ μ F B x) ≫ i.hom ▷ F.obj (B ⊗ x) ≫
      μ F A (B ⊗ x) ≫ F.map (α_ A B x).inv ≫ F.map (m ▷ x) =
    (α_ A' B' (F.obj x)).inv ≫ n ▷ F.obj x ≫ k.hom ▷ F.obj x ≫ μ F C x := by
  have aux := associator_inv_naturality i.hom j.hom (𝟙 (F.obj x))
  rw [tensorHom_id,tensorHom_id,tensorHom_def] at aux
  rw [whisker_exchange_assoc,whiskerLeft_comp,Category.assoc,associativity_inv_assoc,
    ← μ_natural_left,← comp_whiskerRight_assoc n,h,comp_whiskerRight,comp_whiskerRight,
    Category.assoc,Category.assoc]
  erw [← reassoc_of% aux]

include h in
theorem changeLeft_assoc
    (c : ∀ x, d.L.obj (g.L.obj x) ⟶ p.L.obj x) (c' : ∀ x, D.L.obj (G.L.obj x) ⟶ P.L.obj x)
    (a : ∀ x, d.L.map (g.leftIso w x).hom ≫ (d.leftIso v (B ⊗ x)).hom ≫
      (α_ A B x).inv ≫ m ▷ x = c x ≫ (p.leftIso u x).hom)
    (b : ∀ x, D.L.map (G.leftIso W x).hom ≫ (D.leftIso V (B' ⊗ x)).hom ≫
      (α_ A' B' x).inv ≫ n ▷ x = c' x ≫ (P.leftIso U x).hom)
    (x : H) :
    D.L.map ((t) x).hom ≫ ((s) (g.L.obj x)).hom ≫ F.map (c x) =
      c' (F.obj x) ≫ ((r) x).hom := by
  apply (cancel_mono (F.map (p.leftIso u x).hom)).mp
  rw [Category.assoc,Category.assoc,← F.map_comp,← a,Category.assoc,changeLeft_eq,← reassoc_of% b]
  simp only [F.map_comp,← changeLeft_natural_assoc,changeLeft_eq_assoc]
  rw [← D.L.map_comp_assoc,changeLeft_eq,D.L.map_comp,Category.assoc,
    D.leftIso_natural_assoc,nested F i j k m n h]

end CatLib.TensorReassociation.BalancedMove
