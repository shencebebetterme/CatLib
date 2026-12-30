/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:55:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutOperator

/-! # Coherence of operators on open diagrams -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z D E : C} {U V W : Word C}

namespace Operator
variable {r} {A : Operator r X} {B : Operator r Y} {F : Operator r Z}

theorem change_good (A : Operator r X) (e : Y ≅ X) :
    Good (A.change e) A e.hom ∧ Good A (A.change e) e.inv :=
  ⟨fun ⦃_⦄ _ => Family.pull_maps _ _,fun ⦃D⦄ _ => Family.maps_pull _ (e ▷ᵢ D)⟩

theorem pair_out (A : Operator r X) (B : Operator r Y) (P : Family r Z) :
    ((A.pair B).act P).Maps (A.act (B.act P)) (α_ X Y Z).hom :=
  Family.pull_maps _ _

theorem pair_in (A : Operator r X) (B : Operator r Y) (P : Family r Z) :
    (A.act (B.act P)).Maps ((A.pair B).act P) (α_ X Y Z).inv :=
  Family.maps_pull _ _

theorem unit_out (P : Family r X) : ((unit r).act P).Maps P (λ_ X).hom :=
  Family.pull_maps _ _

theorem unit_in (P : Family r X) : P.Maps ((unit r).act P) (λ_ X).inv :=
  Family.maps_pull _ _

theorem Good.whiskerLeft {f} (h : Good A B f) (F : Operator r Z) :
    Good (F.pair A) (F.pair B) (Z ◁ f) := by
  intro D P
  convert (pair_out F A P).comp ((F.map (h P)).comp (pair_in F B P)) using 1
  monoidal

theorem Good.whiskerRight {f} (h : Good A B f) (F : Operator r Z) :
    Good (A.pair F) (B.pair F) (f ▷ Z) := by
  intro D P
  convert (pair_out A F P).comp ((h (F.act P)).comp (pair_in B F P)) using 1
  monoidal

theorem Good.tensor {H : Operator r D} {f g} (h : Good A B f) (l : Good F H g) :
    Good (A.pair F) (B.pair H) (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact (h.whiskerRight F).comp (l.whiskerLeft B)

variable (A B F)

theorem left :
    Good ((unit r).pair A) A (λ_ X).hom ∧ Good A ((unit r).pair A) (λ_ X).inv := by
  constructor
  · intro D P
    convert (pair_out (unit r) A P).comp (unit_out (A.act P)) using 1
    monoidal
  · intro D P
    convert (unit_in (A.act P)).comp (pair_in (unit r) A P) using 1
    monoidal

theorem right :
    Good (A.pair (unit r)) A (ρ_ X).hom ∧ Good A (A.pair (unit r)) (ρ_ X).inv := by
  constructor
  · intro D P
    convert (pair_out A (unit r) P).comp (A.map (unit_out P)) using 1
    monoidal
  · intro D P
    convert (A.map (unit_in P)).comp (pair_in A (unit r) P) using 1
    monoidal

theorem assoc :
    Good ((A.pair B).pair F) (A.pair (B.pair F)) (α_ X Y Z).hom ∧
    Good (A.pair (B.pair F)) ((A.pair B).pair F) (α_ X Y Z).inv := by
  constructor
  · intro D P
    convert ((pair_out (A.pair B) F P).comp (pair_out A B (F.act P))).comp
      ((A.map (pair_in B F P)).comp (pair_in A (B.pair F) P)) using 1
    monoidal
  · intro D P
    convert ((pair_out A (B.pair F) P).comp (A.map (pair_out B F P))).comp
      ((pair_in A B (F.act P)).comp (pair_in (A.pair B) F P)) using 1
    monoidal


theorem Good.empty {f : 𝟙_ C ⟶ 𝟙_ C} (h : Good (unit r) (unit r) f) :
    Traced r .nil .nil f := by
  let a := (λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).inv ▷ (𝟙_ C)
  have ha : ((unit r).act (Family.empty r)).holds .nil .nil a := by
    change Traced r .nil .nil ((a ≫ (λ_ (𝟙_ C)).hom ▷ (𝟙_ C)) ≫ (λ_ _).hom)
    convert Traced.framed (Framed.refl r .nil) using 1
    dsimp only [a,Word.obj,Iso.refl_hom]
    monoidal
  have hb := h (Family.empty r) ha
  change Traced r .nil .nil (((a ≫ (f ▷ (𝟙_ C)) ▷ (𝟙_ C)) ≫
    (λ_ (𝟙_ C)).hom ▷ (𝟙_ C)) ≫ (λ_ _).hom) at hb
  convert hb using 1
  dsimp only [a]
  monoidal

end Operator

end CatLib.Frobenius.Alexander
