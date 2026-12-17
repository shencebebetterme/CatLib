/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:33:51 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Presentation

/-! # The linear category of oriented tangles -/

@[expose] public section
namespace CatLib.OrientedBrauer
open CategoryTheory
universe v
variable {k : Type v} [CommRing k] (t : k) (σ : Option k)

/-- An oriented tensor word at the specified loop parameter. -/
structure Word {k : Type v} [CommRing k] (t : k) (σ : Option k) : Type (v+1) where
  boundary : Boundary

/-- The generating strand. -/
def positive : Word t σ := ⟨.up⟩

/-- Its right dual. -/
def negative : Word t σ := ⟨.down⟩

def relations (a b : Boundary) : Setoid (Term k σ a b) :=
  ⟨Rel t σ, Rel.refl, Rel.symm, Rel.trans⟩

/-- Equivalence classes of linear combinations of tangles. -/
abbrev Tangle (a b : Boundary) := Quotient (relations t σ a b)

variable {t σ}

theorem sound {a b : Boundary} {f g : Term k σ a b} (h : Rel t σ f g) :
    Quotient.mk (relations t σ a b) f = Quotient.mk (relations t σ a b) g :=
  Quotient.sound h

instance : Category.{v} (Word t σ) where
  Hom x y := Tangle t σ x.boundary y.boundary
  id x := Quotient.mk (relations t σ _ _) (.ident x.boundary)
  comp := Quotient.map₂ Term.comp (fun _ _ h _ _ j => Rel.comp h j)
  id_comp := by rintro _ _ ⟨f⟩; exact sound (.id_comp f)
  comp_id := by rintro _ _ ⟨f⟩; exact sound (.comp_id f)
  assoc := by rintro _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; exact sound (.comp_assoc f g h)

variable {a b : Boundary}

instance : Zero (Tangle t σ a b) where
  zero := Quotient.mk (relations t σ _ _) .zero

instance : Add (Tangle t σ a b) where
  add := Quotient.map₂ Term.add (fun _ _ h _ _ j => Rel.add h j)

instance : Neg (Tangle t σ a b) where
  neg := Quotient.map (Term.scale (-1 : k)) (fun _ _ h => Rel.scale _ h)

instance : AddCommGroup (Tangle t σ a b) where
  add_assoc := by rintro ⟨f⟩ ⟨g⟩ ⟨h⟩; exact sound (.add_assoc f g h)
  zero_add := by rintro ⟨f⟩; exact sound (.zero_add f)
  add_zero := by rintro ⟨f⟩; exact sound (.add_zero f)
  neg_add_cancel := by rintro ⟨f⟩; exact sound (.add_neg f)
  add_comm := by rintro ⟨f⟩ ⟨g⟩; exact sound (.add_comm f g)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module k (Tangle t σ a b) where
  smul r := Quotient.map (Term.scale r) (fun _ _ h => Rel.scale _ h)
  one_smul := by rintro ⟨f⟩; exact sound (.one_smul f)
  zero_smul := by rintro ⟨f⟩; exact sound (.zero_smul f)
  mul_smul := by rintro r s ⟨f⟩; exact sound (.mul_smul r s f)
  smul_zero r := sound (.smul_zero a b r)
  smul_add := by rintro r ⟨f⟩ ⟨g⟩; exact sound (.smul_add r f g)
  add_smul := by rintro r s ⟨f⟩; exact sound (.add_smul r s f)

instance : Preadditive (Word t σ) where
  homGroup x y := inferInstanceAs (AddCommGroup (Tangle t σ x.boundary y.boundary))
  add_comp := by rintro _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; exact sound (.add_comp f g h)
  comp_add := by rintro _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; exact sound (.comp_add f g h)

instance : Linear k (Word t σ) where
  homModule x y := inferInstanceAs (Module k (Tangle t σ x.boundary y.boundary))
  smul_comp := by rintro _ _ _ r ⟨f⟩ ⟨g⟩; exact sound (.smul_comp r f g)
  comp_smul := by rintro _ _ _ ⟨f⟩ r ⟨g⟩; exact sound (.comp_smul r f g)

/-- The morphism represented by a tangle expression. -/
def diagram {x y : Word t σ} (f : Term k σ x.boundary y.boundary) : x ⟶ y :=
  Quotient.mk (relations t σ _ _) f

end CatLib.OrientedBrauer
