/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:39:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorFunctor

/-! # Associativity edges after applying a tensor functor to the coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.FactorImage
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal
open FactorTrees
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (J : C ⥤ D) [J.Monoidal]
  {X Y Z T M N L F : D} {A B U V W R S K E H : C}
set_option backward.isDefEq.respectTransparency false

def liftPair (a : J.obj U ⊗ M ≅ Y) (b : J.obj V ⊗ L ≅ X ⊗ M)
    (s : J.obj A ⊗ X ≅ X ⊗ J.obj U) :
    J.obj (A ⊗ V) ⊗ L ≅ X ⊗ Y :=
  pair J (FactorTrees.insert s a) b

theorem pair_change (a : J.obj U ⊗ M ≅ X) (a' : J.obj V ⊗ M ≅ X) (b : J.obj W ⊗ L ≅ M)
    (f : U ⟶ V) (h : a.hom = J.map f ▷ M ≫ a'.hom) :
    (pair J a b).hom = J.map (f ▷ W) ▷ L ≫ (pair J a' b).hom := by
  simpa only [comp_id] using pair_outer J a a' b f (𝟙 X) (by rw [comp_id,h])

theorem lift_split (a : J.obj U ⊗ M ≅ Y) (b : J.obj V ⊗ N ≅ M) (c : J.obj W ⊗ L ≅ X ⊗ N)
    (s : J.obj A ⊗ X ≅ X ⊗ J.obj U) (t : J.obj B ⊗ X ≅ X ⊗ J.obj V)
    (u : J.obj S ⊗ X ≅ X ⊗ J.obj (U ⊗ V))
    (f : S ⟶ A ⊗ B)
    (hf : u.hom ≫ X ◁ δ J U V = (J.map f ≫ δ J A B) ▷ X ≫ (stack s t).hom) :
    (liftPair J (pair J a b) c u).hom =
      J.map (f ▷ W) ▷ L ≫ J.map (α_ A B W).hom ▷ L ≫
        (pair J (FactorTrees.insert s a) (liftPair J b c t)).hom := by
  unfold liftPair
  rw [pair_change J _ _ _ _ (insert_pair J s t u a b f hf),pair_assoc]

/-- Moving from X((YZ)T) to (X(YZ))T. -/
theorem lift_append (a : J.obj U ⊗ M ≅ Y) (b : J.obj V ⊗ N ≅ M ⊗ Z) (c : J.obj W ⊗ L ≅ X ⊗ N)
    (d : J.obj E ⊗ F ≅ X ⊗ M) (e : J.obj H ⊗ L ≅ F ⊗ Z)
    (s : J.obj A ⊗ X ≅ X ⊗ J.obj U) (t : J.obj B ⊗ X ≅ X ⊗ J.obj V) (u : J.obj S ⊗ X ≅ X ⊗ J.obj (U ⊗ V))
    (f : S ⟶ A ⊗ B) (p : B ⊗ W ⟶ E ⊗ H)
    (hf : u.hom ≫ X ◁ δ J U V = (J.map f ≫ δ J A B) ▷ X ≫ (stack s t).hom)
    (hp : (liftPair J b c t).hom ≫ (α_ X M Z).inv = J.map p ▷ L ≫ (pair J (FactorTrees.append d Z) e).hom) :
    (liftPair J (pair J (FactorTrees.append a Z) b) c u).hom ≫ (α_ X Y Z).inv =
      J.map (f ▷ W ≫ (α_ A B W).hom ≫ A ◁ p ≫ (α_ A E H).inv) ▷ L ≫
        (pair J (FactorTrees.append (liftPair J a d s) Z) e).hom := by
  rw [lift_split J (FactorTrees.append a Z) b c s t u f hf]
  simp only [J.map_comp,comp_whiskerRight,assoc]
  rw [pair_exchange J _ _ _ _ _ _ _ (insert_append s a Z) hp,pair_rev]
  unfold liftPair
  rw [Iso.ext (append_pair J (FactorTrees.insert s a) d Z)]

/-- Moving from X(Y(ZT)) to (XY)(ZT). -/
theorem lift_insert (a : J.obj R ⊗ M ≅ Z) (b : J.obj V ⊗ N ≅ Y ⊗ M) (c : J.obj W ⊗ L ≅ X ⊗ N)
    (d : J.obj E ⊗ F ≅ X ⊗ Y) (e : J.obj H ⊗ L ≅ F ⊗ M)
    (s : J.obj A ⊗ X ≅ X ⊗ J.obj U) (t : J.obj B ⊗ X ≅ X ⊗ J.obj V) (u : J.obj S ⊗ X ≅ X ⊗ J.obj (U ⊗ V))
    (v : J.obj U ⊗ Y ≅ Y ⊗ J.obj R) (w : J.obj K ⊗ F ≅ F ⊗ J.obj R)
    (f : S ⟶ A ⊗ B) (p : B ⊗ W ⟶ E ⊗ H) (q : A ⊗ E ⟶ E ⊗ K)
    (hf : u.hom ≫ X ◁ δ J U V = (J.map f ≫ δ J A B) ▷ X ≫ (stack s t).hom)
    (hp : (liftPair J b c t).hom ≫ (α_ X Y M).inv = J.map p ▷ L ≫ (pair J (FactorTrees.append d M) e).hom)
    (hq : (pair J (across s v) d).hom = J.map q ▷ F ≫ (pair J (FactorTrees.append d (J.obj R)) w).hom) :
    (liftPair J (liftPair J a b v) c u).hom ≫ (α_ X Y Z).inv =
      J.map (f ▷ W ≫ (α_ A B W).hom ≫ A ◁ p ≫ (α_ A E H).inv ≫ q ▷ H ≫ (α_ E K H).hom) ▷ L ≫
        (pair J (FactorTrees.append d Z) (liftPair J a e w)).hom := by
  rw [show liftPair J a b v = pair J (FactorTrees.insert v a) b from rfl,
    lift_split J (FactorTrees.insert v a) b c s t u f hf]
  simp only [J.map_comp,comp_whiskerRight,assoc]
  rw [pair_exchange J _ _ _ _ _ _ _ (insert_insert s v a) hp,pair_rev,
    pair_change J _ _ _ _ (slide J a d (across s v) w q hq),pair_assoc]
  rfl

theorem append_inner (d : J.obj E ⊗ F ≅ X) (a : J.obj A ⊗ L ≅ F ⊗ Z ⊗ T)
    (b : J.obj B ⊗ M ≅ F ⊗ Z) (c : J.obj H ⊗ L ≅ M ⊗ T)
    (p : A ⟶ B ⊗ H)
    (h : a.hom ≫ (α_ F Z T).inv = J.map p ▷ L ≫ (pair J (FactorTrees.append b T) c).hom) :
    (pair J (FactorTrees.append d (Z ⊗ T)) a).hom ≫ (α_ X Z T).inv =
      J.map (E ◁ p ≫ (α_ E B H).inv) ▷ L ≫
        (pair J (FactorTrees.append (pair J (FactorTrees.append d Z) b) T) c).hom := by
  rw [pair_exchange J _ _ _ _ _ _ _ (append_step d Z T) h,pair_rev,
    Iso.ext (append_pair J (FactorTrees.append d Z) b T),J.map_comp,comp_whiskerRight,assoc]

end CatLib.FactorImage
