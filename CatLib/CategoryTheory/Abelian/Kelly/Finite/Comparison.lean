/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:54:34 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Finite.Free
public import CatLib.CategoryTheory.Abelian.Kelly.Finite.Bilinear


/-! # Testing the universal property on two generating subcategories
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Finite
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch LinearTensorProduct

variable (k : Type u) [CommRing k]
  (X : Type u) [SmallCategory X] [Preadditive X] [Linear k X]
  (Y : Type u) [SmallCategory Y] [Preadditive Y] [Linear k Y]
  (E : Type v) [Category.{u} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
  (C D P : Type u) [SmallCategory C] [SmallCategory D] [SmallCategory P]
  [Preadditive C] [Preadditive D] [Preadditive P] [Linear k C] [Linear k D] [Linear k P]
  [HasFiniteColimits C] [HasFiniteColimits D] [HasFiniteColimits P]

variable {X Y C D P}
  (i : X ⥤ C) [i.Additive] [i.Linear k] (j : Y ⥤ D) [j.Additive] [j.Linear k]

def both : Birex k C D E ⥤ Lin k X (Lin k Y E) :=
  Internal.curry k C D E ⋙ onGenerators k i (Rex k D E) ⋙ post k (onGenerators k j E) X

theorem both_equivalence [(onGenerators k i (Rex k D E)).IsEquivalence]
    [(onGenerators k j E).IsEquivalence] : (both k E i j).IsEquivalence := by
  have := post_equivalence k (C := X) (onGenerators k j E)
  unfold both
  infer_instance

open scoped Prod

def evaluated (T : Birex k C D E) :
    (forgetPair k X Y E).obj ((both k E i j).obj T) ≅ Functor.curry.obj (i.prod j ⋙ T.obj) :=
  NatIso.ofComponents (fun A => NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro B B' f
    change T.obj.map (𝟙 (i.obj A) ×ₘ j.map f) ≫ 𝟙 _ =
      𝟙 _ ≫ T.obj.map (i.map (𝟙 A) ×ₘ j.map f)
    rw [comp_id,id_comp,i.map_id])) (by
      intro A A' f
      refine NatTrans.ext (funext fun B => ?_)
      change T.obj.map (i.map f ×ₘ 𝟙 (j.obj B)) ≫ 𝟙 _ =
        𝟙 _ ≫ T.obj.map (i.map f ×ₘ j.map (𝟙 B))
      rw [comp_id,id_comp,j.map_id])

variable (s : LinearTensorProduct k X Y ⥤ P) [s.Additive] [s.Linear k]
  (T : Birex k C D P) (e : i.prod j ⋙ T.obj ≅ exterior k X Y ⋙ s)

/-- The two routes from right exact functors on P to maps on the
generating pairs agree up to natural isomorphism. -/
def compare :
    precompose T E ⋙ both k E i j ≅ onGenerators k s E ⋙ onPairs k X Y E :=
  NatIso.ofComponents (fun F => (forgetPair k X Y E).preimageIso
    (evaluated k E i j ((precompose T E).obj F) ≪≫
      Functor.curry.mapIso (Functor.isoWhiskerRight e F.obj))) (by
      intro F G f
      apply (forgetPair k X Y E).map_injective
      rw [Functor.map_comp,Functor.map_comp]
      dsimp only [Functor.preimageIso]
      rw [Functor.map_preimage,Functor.map_preimage]
      refine NatTrans.ext (funext fun A => NatTrans.ext (funext fun B => ?_))
      change f.hom.app _ ≫ (𝟙 _ ≫ G.obj.map (e.hom.app (A,B))) =
        (𝟙 _ ≫ F.obj.map (e.hom.app (A,B))) ≫ f.hom.app _
      rw [id_comp,id_comp]
      exact (f.hom.naturality (e.hom.app (A,B))).symm)

include e in
theorem from_generators [(onGenerators k i (Rex k D E)).IsEquivalence]
    [(onGenerators k j E).IsEquivalence] [(onGenerators k s E).IsEquivalence] :
    (precompose T E).IsEquivalence := by
  have := both_equivalence k E i j
  have := Functor.isEquivalence_of_iso (compare k E i j s T e).symm
  exact Functor.isEquivalence_of_comp_right _ (both k E i j)

end CatLib.Kelly.Finite
