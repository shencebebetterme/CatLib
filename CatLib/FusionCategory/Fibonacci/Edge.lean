/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:42:24 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Local

/-! # Edges for the Fibonacci action

An isomorphism along an increasing edge determines the two descending
inclusions by inserting the cup and the trivalent vertex. The corresponding
projections use the cap and multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- A normalized edge with inclusion and projection `i ≫ p = 𝟙 _`. -/
structure Edge (a b : C) where
  i : b ⟶ a
  p : a ⟶ b
  split : i ≫ p = 𝟙 _

variable {X Y m n p q : C}

/-- Left Fibonacci string, starting at the lower of two simples. -/
structure Left (X m n : C) where
  localData : Local X
  e : n ≅ X ⊗ m

/-- Right Fibonacci string, starting at the lower of two simples. -/
structure Right (Y m n : C) where
  localData : Local Y
  e : n ≅ m ⊗ Y

namespace Left
variable (l : Left X m n)

def up : Edge (X ⊗ m) n := ⟨l.e.hom, l.e.inv,l.e.hom_inv_id⟩

def down : Edge (X ⊗ n) m where
  i := (λ_ m).inv ≫ l.localData.cup ▷ m ≫ (α_ X X m).hom ≫ X ◁ l.e.inv
  p := X ◁ l.e.hom ≫ (α_ X X m).inv ≫ l.localData.cap ▷ m ≫ (λ_ m).hom
  split := by
    simp only [Category.assoc,← whiskerLeft_comp_assoc,Iso.inv_hom_id,whiskerLeft_id,
      Category.id_comp,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,l.localData.cup_cap,
      id_whiskerRight]

def loop : Edge (X ⊗ n) n where
  i := l.e.hom ≫ l.localData.tr ▷ m ≫ (α_ X X m).hom ≫ X ◁ l.e.inv
  p := X ◁ l.e.hom ≫ (α_ X X m).inv ≫ l.localData.mul ▷ m ≫ l.e.inv
  split := by
    simp only [Category.assoc,← whiskerLeft_comp_assoc,Iso.inv_hom_id,whiskerLeft_id,
      Category.id_comp,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,l.localData.tr_mul,
      id_whiskerRight,Iso.hom_inv_id]

end Left

namespace Right
variable (r : Right Y m n)

def up : Edge (m ⊗ Y) n := ⟨r.e.hom, r.e.inv,r.e.hom_inv_id⟩

def down : Edge (n ⊗ Y) m where
  i := (ρ_ m).inv ≫ m ◁ r.localData.cup ≫ (α_ m Y Y).inv ≫ r.e.inv ▷ Y
  p := r.e.hom ▷ Y ≫ (α_ m Y Y).hom ≫ m ◁ r.localData.cap ≫ (ρ_ m).hom
  split := by
    simp only [Category.assoc,← comp_whiskerRight_assoc,Iso.inv_hom_id,id_whiskerRight,
      Category.id_comp,Iso.inv_hom_id_assoc,← whiskerLeft_comp_assoc,r.localData.cup_cap,
      whiskerLeft_id]

def loop : Edge (n ⊗ Y) n where
  i := r.e.hom ≫ m ◁ r.localData.tr ≫ (α_ m Y Y).inv ≫ r.e.inv ▷ Y
  p := r.e.hom ▷ Y ≫ (α_ m Y Y).hom ≫ m ◁ r.localData.mul ≫ r.e.inv
  split := by
    simp only [Category.assoc,← comp_whiskerRight_assoc,Iso.inv_hom_id,id_whiskerRight,
      Category.id_comp,Iso.inv_hom_id_assoc,← whiskerLeft_comp_assoc,r.localData.tr_mul,
      whiskerLeft_id,Iso.hom_inv_id]

end Right

/-- The two scalar entries of the interchange with fixed intermediate
objects `n` (first left) and `p` (first right), and target `q`. -/
structure Entry (l : Edge (X ⊗ m) n) (r : Edge (m ⊗ Y) p)
    (l' : Edge (X ⊗ p) q) (r' : Edge (n ⊗ Y) q) (a b : ℂ) : Prop where
  front : l'.i ≫ X ◁ r.i ≫ (α_ X m Y).inv ≫ l.p ▷ Y ≫ r'.p = a • 𝟙 q
  back : r'.i ≫ l.i ▷ Y ≫ (α_ X m Y).hom ≫ X ◁ r.p ≫ l'.p = b • 𝟙 q


/-- The nine elementary entries for a four-vertex orbit. -/
structure Square (l : Left X m n) (r : Right Y m p) (s : Left X p q) (t : Right Y n q)
    (k : ℂˣ) : Prop where
  mm : Entry l.up r.up s.up t.up k (↑(k⁻¹))
  nm : Entry l.down t.up s.down r.up (↑(k⁻¹)) k
  ns : Entry l.loop t.up s.loop t.up 1 1
  pm : Entry s.up r.down l.up t.down (↑(k⁻¹)) k
  ps : Entry s.up r.loop s.up t.loop 1 1
  qmm : Entry s.down t.down l.down r.down k (↑(k⁻¹))
  qsm : Entry s.loop t.down l.loop t.down 1 1
  qms : Entry s.down t.loop s.down r.loop 1 1
  qss : Entry s.loop t.loop s.loop t.loop 1 1

/-- The seven elementary entries for a two-vertex orbit. The final four
are the nontrivial two-by-two block at the higher vertex. -/
structure Digon (l : Left X m n) (r : Right Y m n) (k : ℂˣ) : Prop where
  mm : Entry l.up r.up l.down r.down ((k : ℂ)^2) ((↑(k⁻¹) : ℂ)^2)
  mn : Entry l.up r.up l.loop r.loop k (↑(k⁻¹))
  nm : Entry l.loop r.loop l.down r.down k (↑(k⁻¹))
  nmm : Entry l.down r.down l.up r.up (alpha * (↑(k⁻¹) : ℂ)^2) (alpha * (k : ℂ)^2)
  nms : Entry l.down r.loop l.loop r.up (↑(k⁻¹)) (alpha * (k : ℂ))
  nsm : Entry l.loop r.down l.up r.loop (alpha * (↑(k⁻¹) : ℂ)) k
  nss : Entry l.loop r.loop l.loop r.loop (-alpha) (-alpha)

end CatLib.Fibonacci
