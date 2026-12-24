/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:27:50 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ProductClass

/-! # Linear operations and composition of comparison diagrams
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Preadditive C] {P Q : Augmented C}

namespace Lifting

variable {m n : ℕ} {Y : C} {g g' : P.obj (m+1) ⟶ Q.obj 0}
  (l : P.Lifting Q m g) (l' : P.Lifting Q m g')

def add : P.Lifting Q m (g+g') where
  map j := l.map j + l'.map j
  start := by rw [Preadditive.add_comp, l.start, l'.start]
  step j := by rw [Preadditive.add_comp, Preadditive.comp_add, l.step, l'.step]

variable (k : Type*) [CommRing k] [Linear k C]

def smul (a : k) : P.Lifting Q m (a • g) where
  map j := a • l.map j
  start := by rw [Linear.smul_comp, l.start]
  step j := by rw [Linear.smul_comp, Linear.comp_smul, l.step]

theorem add_product (f : Q.cocycles k Y n) :
    (l.add l').product k f = l.product k f + l'.product k f := by
  apply Subtype.ext
  exact Preadditive.add_comp _ _ _ _ _ _

theorem smul_product (a : k) (f : Q.cocycles k Y n) :
    (l.smul k a).product k f = a • l.product k f := by
  apply Subtype.ext
  exact Linear.smul_comp _ _ _ _ _ _

theorem product_add (f f' : Q.cocycles k Y n) :
    l.product k (f+f') = l.product k f + l.product k f' := by
  apply Subtype.ext
  exact Preadditive.comp_add _ _ _ _ _ _

theorem product_smul (a : k) (f : Q.cocycles k Y n) :
    l.product k (a • f) = a • l.product k f := by
  apply Subtype.ext
  exact Linear.comp_smul _ _ _ _ _ _

variable {R : Augmented C} {f : Q.obj (n+1) ⟶ R.obj 0}

/-- Paste two comparison diagrams. -/
def comp (r : Q.Lifting R n f) : P.Lifting R (m+n) (l.compose n f) where
  map j := P.castTerm (Nat.add_assoc m n j) ≫ l.map (n+j) ≫ r.map j
  start := by
    rw [assoc, assoc, r.start]
    exact id_comp _
  step j := by
    rw [d_castTerm_assoc, assoc, assoc, ← r.step, ← assoc (l.map _)]
    erw [← l.step (n+j)]
    simp only [assoc]

end Lifting

end CatLib.Augmented
