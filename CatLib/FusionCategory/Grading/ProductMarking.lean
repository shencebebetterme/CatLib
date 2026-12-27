/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:02:21 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ProductLineator
public import CatLib.TensorCategory.Extension.UnitTranslationMap

/-!
# The neutral map induced by a product equivalence

The left lineator at the unit and the comparison of units determine
the map on the prescribed base. Its tensor compatibility is forced by
the left outer square for the multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P Q : PicardMultiplication k G B}
    {a : P.CoherentReassociation} {b : Q.CoherentReassociation}

namespace CoherentReassociation
variable (a)
local notation "J" => marking a
local notation "U" => 𝟙_ a.pieces

@[reassoc] theorem unitMark_natural {T S : B} (f : T ⟶ S) :
    P.leftActMap f (U) ≫ (a.unitMark S).hom = (a.unitMark T).hom ≫ (J).map f :=
  a.frame.natural f

@[reassoc] theorem left_mark (T S : B) :
    (a.left T ((J).obj S)).hom ≫ μ (J) T S =
      (P.translateLeft T).map (a.unitMark S).inv ≫
        P.leftActComp T S (U) ≫ (a.unitMark (T ⊗ S)).hom := by
  change ((P.translateLeft T).map (λ_ ((J).obj S)).inv ≫ P.leftMove T (U) ((J).obj S) ≫
    (a.unitMark T).hom ▷ (J).obj S) ≫ _ = _
  rw [Category.assoc,Category.assoc,a.marking_tensor,← Functor.map_comp_assoc,Iso.inv_hom_id,
    CategoryTheory.Functor.map_id,Category.id_comp]

end CoherentReassociation

namespace ProductIso
variable (j : P.ProductIso Q) (w : j.Intertwines a.val b.val)
local notation "J" => CoherentReassociation.marking a
local notation "K" => CoherentReassociation.marking b
local notation "U" => 𝟙_ a.pieces
local notation "V" => 𝟙_ b.pieces
local notation "F" => CategoryTheory.Equivalence.functor
  (HomogeneousSystem.Comparison.equiv (ProductMap.piecesComparison (ProductIso.toProductMap j) w))

def unitIso (T : B) : (K).obj T ≅ (F).obj ((J).obj T) :=
  (b.unitMark T).symm ≪≫ (Q.translateLeft T).mapIso (εIso (F)) ≪≫
    j.act T (U) ≪≫ (F).mapIso (a.unitMark T)

def markingIso : (K) ≅ (J) ⋙ (F) :=
  NatIso.ofComponents (j.unitIso w) (by
    intro T S f
    apply (cancel_epi (b.unitMark T).hom).mp
    rw [← Category.assoc,← b.unitMark_natural,Category.assoc]
    change _ ≫ (b.unitMark S).hom ≫ (b.unitMark S).inv ≫ (Q.translateLeft S).map (ε (F)) ≫ (j.act S (U)).hom ≫
        (F).map (a.unitMark S).hom =
      (b.unitMark T).hom ≫ ((b.unitMark T).inv ≫ (Q.translateLeft T).map (ε (F)) ≫
        (j.act T (U)).hom ≫ (F).map (a.unitMark T).hom) ≫ (F).map ((J).map f)
    erw [Iso.hom_inv_id_assoc,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
      Q.leftActMap_natural_assoc,j.act_left_assoc,← (F).map_comp,a.unitMark_natural,
      (F).map_comp,Category.assoc])

theorem unitIso_action (T : B) (x : a.pieces) :
    (j.act T x).hom ≫ (F).map (a.left T x).hom ≫ δ (F) ((J).obj T) x =
      (b.left T ((F).obj x)).hom ≫ (j.unitIso w T).hom ▷ (F).obj x := by
  exact TensorReassociation.BalancedMove.leftIso_map (a.unitMove T) (b.unitMove T)
    (a.unitMark T) (b.unitMark T) (F) (j.act T) (j.act_right T) (j.act_product T) x

end ProductIso
end CatLib.PicardMultiplication
