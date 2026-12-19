/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:53:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorTransport

/-! # Pentagon edges in factor coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.FactorTrees
open CategoryTheory MonoidalCategory Category
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X Y Z T U V W M L N A B D E F H K Q R S : C}
set_option backward.isDefEq.respectTransparency false

theorem nest_change (a : U ⊗ M ≅ X) (a' : V ⊗ M ≅ X) (b : W ⊗ L ≅ M)
    (f : U ⟶ V) (h : a.hom = f ▷ M ≫ a'.hom) :
    (nest a b).hom = f ▷ W ▷ L ≫ (nest a' b).hom := by
  simpa only [comp_id] using nest_outer a a' b f (𝟙 X) (by rw [comp_id,h])

/-- Moving from X((YZ)T) to (X(YZ))T. -/
theorem lift_append (a : U ⊗ M ≅ Y) (b : V ⊗ N ≅ M ⊗ Z) (c : W ⊗ L ≅ X ⊗ N)
    (d : E ⊗ F ≅ X ⊗ M) (e : H ⊗ L ≅ F ⊗ Z)
    (s : A ⊗ X ≅ X ⊗ U) (t : B ⊗ X ≅ X ⊗ V) (u : D ⊗ X ≅ X ⊗ (U ⊗ V))
    (f : D ⟶ A ⊗ B) (p : B ⊗ W ⟶ E ⊗ H)
    (hf : u.hom = f ▷ X ≫ (stack s t).hom)
    (hp : (liftRight b c t).hom ≫ (α_ X M Z).inv = p ▷ L ≫ (nest (append d Z) e).hom) :
    (liftRight (nest (append a Z) b) c u).hom ≫ (α_ X Y Z).inv =
      (f ▷ W ≫ (α_ A B W).hom ≫ A ◁ p ≫ (α_ A E H).inv) ▷ L ≫
        (nest (append (liftRight a d s) Z) e).hom := by
  rw [lift_split (append a Z) b c s t u f hf]
  simp only [comp_whiskerRight,assoc]
  rw [nest_exchange _ _ _ _ _ _ _ (insert_append s a Z) hp,nest_rev]
  unfold liftRight
  rw [Iso.ext (append_nest (insert s a) d Z)]

/-- Moving from X(Y(ZT)) to (XY)(ZT). -/
theorem lift_insert (a : R ⊗ M ≅ Z) (b : V ⊗ N ≅ Y ⊗ M) (c : W ⊗ L ≅ X ⊗ N)
    (d : E ⊗ F ≅ X ⊗ Y) (e : H ⊗ L ≅ F ⊗ M)
    (s : A ⊗ X ≅ X ⊗ U) (t : B ⊗ X ≅ X ⊗ V) (u : D ⊗ X ≅ X ⊗ (U ⊗ V))
    (v : U ⊗ Y ≅ Y ⊗ R) (w : K ⊗ F ≅ F ⊗ R)
    (f : D ⟶ A ⊗ B) (p : B ⊗ W ⟶ E ⊗ H) (q : A ⊗ E ⟶ E ⊗ K)
    (hf : u.hom = f ▷ X ≫ (stack s t).hom)
    (hp : (liftRight b c t).hom ≫ (α_ X Y M).inv = p ▷ L ≫ (nest (append d M) e).hom)
    (hq : (nest (across s v) d).hom = q ▷ F ≫ (nest (append d R) w).hom) :
    (liftRight (liftRight a b v) c u).hom ≫ (α_ X Y Z).inv =
      (f ▷ W ≫ (α_ A B W).hom ≫ A ◁ p ≫ (α_ A E H).inv ≫ q ▷ H ≫ (α_ E K H).hom) ▷ L ≫
        (nest (append d Z) (liftRight a e w)).hom := by
  rw [show liftRight a b v = nest (insert v a) b from rfl,
    lift_split (insert v a) b c s t u f hf]
  simp only [comp_whiskerRight,assoc]
  rw [nest_exchange _ _ _ _ _ _ _ (insert_insert s v a) hp,nest_rev,
    nest_change _ _ _ _ (insert_slide a d (across s v) w q hq),nest_assoc]
  rfl

theorem append_step (d : E ⊗ F ≅ X) (Z T : C) :
    (append d (Z ⊗ T)).hom ≫ (α_ X Z T).inv =
      E ◁ (α_ F Z T).inv ≫ (append (append d Z) T).hom := by
  dsimp only [append,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom]
  monoidal

theorem append_inner (d : E ⊗ F ≅ X) (a : A ⊗ L ≅ F ⊗ Z ⊗ T)
    (b : B ⊗ M ≅ F ⊗ Z) (c : H ⊗ L ≅ M ⊗ T)
    (p : A ⟶ B ⊗ H) (h : a.hom ≫ (α_ F Z T).inv = p ▷ L ≫ (nest (append b T) c).hom) :
    (nest (append d (Z ⊗ T)) a).hom ≫ (α_ X Z T).inv =
      (E ◁ p ≫ (α_ E B H).inv) ▷ L ≫ (nest (append (nest (append d Z) b) T) c).hom := by
  rw [nest_exchange _ _ _ _ _ _ _ (append_step d Z T) h,nest_rev,
    Iso.ext (append_nest (append d Z) b T),comp_whiskerRight,assoc]

/-- The pentagon remains true after changing the five vertices and cancelling
the common last factor. -/
theorem pentagon_cancel [(tensorRight L).Faithful]
    (a : A ⊗ L ≅ X ⊗ Y ⊗ Z ⊗ T) (b : B ⊗ L ≅ X ⊗ (Y ⊗ Z) ⊗ T)
    (c : D ⊗ L ≅ (X ⊗ Y ⊗ Z) ⊗ T) (d : E ⊗ L ≅ ((X ⊗ Y) ⊗ Z) ⊗ T)
    (e : F ⊗ L ≅ (X ⊗ Y) ⊗ (Z ⊗ T)) {f : A ⟶ B} {g : B ⟶ D} {h : D ⟶ E}
    {j : A ⟶ F} {k : F ⟶ E}
    (hf : a.hom ≫ X ◁ (α_ Y Z T).inv = f ▷ L ≫ b.hom)
    (hg : b.hom ≫ (α_ X (Y ⊗ Z) T).inv = g ▷ L ≫ c.hom)
    (hh : c.hom ≫ (α_ X Y Z).inv ▷ T = h ▷ L ≫ d.hom)
    (hj : a.hom ≫ (α_ X Y (Z ⊗ T)).inv = j ▷ L ≫ e.hom)
    (hk : e.hom ≫ (α_ (X ⊗ Y) Z T).inv = k ▷ L ≫ d.hom) :
    f ≫ g ≫ h = j ≫ k := by
  apply (tensorRight L).map_injective
  apply (cancel_mono d.hom).mp
  change (f ≫ g ≫ h) ▷ L ≫ d.hom = (j ≫ k) ▷ L ≫ d.hom
  simp only [comp_whiskerRight,assoc]
  rw [← hh,← assoc (g ▷ L),← hg,assoc b.hom,← assoc (f ▷ L) b.hom,← hf,← hk,← assoc (j ▷ L),← hj]
  monoidal

theorem append_outer (a : U ⊗ M ≅ X) (a' : V ⊗ M ≅ Y) (b : W ⊗ L ≅ M ⊗ Z)
    (f : U ⟶ V) (g : X ⟶ Y) (h : a.hom ≫ g = f ▷ M ≫ a'.hom) :
    (nest (append a Z) b).hom ≫ g ▷ Z = f ▷ W ▷ L ≫ (nest (append a' Z) b).hom := by
  apply nest_outer
  simp only [append,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,assoc]
  rw [← comp_whiskerRight,h,comp_whiskerRight,associator_inv_naturality_left_assoc]

end CatLib.FactorTrees
