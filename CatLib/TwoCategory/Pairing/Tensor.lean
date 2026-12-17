/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:49:47 +08:00
-/
module

public import CatLib.TwoCategory.Pairing.Skeleton
public import CatLib.TwoCategory.Gray.Monoid

/-! # Addition as a cubical tensor pseudofunctor

The tensor product adds surface labels and wire labels. The tensor
product of 2-cells multiplies their coefficients. In particular the
interchanger has coefficient one, even away from identity wires.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pairing
open CategoryTheory
open scoped Bicategory

variable {A P : Type*} [AddCommGroup A] [AddCommGroup P]
local notation "B" => Surface A P

/-- Pair two surfaces by addition `(a,b) ↦ a+b`. -/
def join (x : B × B) : B := ⟨x.1.label + x.2.label⟩

/-- The tensor unit lies in component zero. -/
def vacuum : B := ⟨0⟩

/-- A pair of wires `(f,g)` gives a wire of label `f.label + g.label`. -/
def joinWire {x y : B × B} (f : x ⟶ y) : join x ⟶ join y :=
  ⟨f.1.label + f.2.label, congrArg₂ (· + ·) f.1.fixed f.2.fixed⟩

/-- The scalar of a tensor product of 2-cells is their product. -/
def joinCell {x y : B × B} {f g : x ⟶ y} (a : f ⟶ g) : joinWire f ⟶ joinWire g :=
  ⟨a.1.coeff * a.2.coeff, fun h => congrArg₂ (· + ·)
    (a.1.support (left_ne_zero_of_mul h)) (a.2.support (right_ne_zero_of_mul h))⟩

/-- The tensor pseudofunctor on all three levels. -/
def tensor (A P : Type*) [AddCommGroup A] [AddCommGroup P] :
    Surface A P × Surface A P ⥤ᵖ Surface A P where
  obj := join
  map := joinWire
  map₂ := joinCell
  map₂_id _ := Cell.ext (one_mul _)
  map₂_comp a b := Cell.ext (mul_mul_mul_comm a.1.coeff b.1.coeff a.2.coeff b.2.coeff)
  mapId _ := identify (zero_add 0)
  mapComp f g := identify (add_add_add_comm f.1.label g.1.label f.2.label g.2.label)
  map₂_whisker_left _ _ _ a := Cell.ext (show a.1.coeff * a.2.coeff =
    1 * ((a.1.coeff * a.2.coeff) * 1) by simp)
  map₂_whisker_right a _ := Cell.ext (show a.1.coeff * a.2.coeff =
    1 * ((a.1.coeff * a.2.coeff) * 1) by simp)
  map₂_associator _ _ _ := Cell.ext (show (1 : ℂ) * 1 = 1 * (1 * (1 * (1 * 1))) by simp)
  map₂_left_unitor _ := Cell.ext (show (1 : ℂ) * 1 = 1 * (1 * 1) by simp)
  map₂_right_unitor _ := Cell.ext (show (1 : ℂ) * 1 = 1 * (1 * 1) by simp)

/-- All comparison isomorphisms are labelled identities. -/
theorem cubical : Gray.Cubical (tensor A P) where
  normal _ := ⟨_, identify_eqToIso _⟩
  fst _ _ _ := ⟨_, identify_eqToIso _⟩
  snd _ _ _ := ⟨_, identify_eqToIso _⟩

omit [AddCommGroup A] in
/-- Prove equality of pseudofunctors by comparing labels and scalars.
For comparisons one may omit inverse components by uniqueness. -/
theorem labels_ext {D : Type*} [Bicategory D] {F G : D ⥤ᵖ B}
    (ob : ∀ x, (F.obj x).label = (G.obj x).label)
    (ar : ∀ {x y} (f : x ⟶ y), (F.map f).label = (G.map f).label)
    (cell : ∀ {x y} {f g : x ⟶ y} (a : f ⟶ g), (F.map₂ a).coeff = (G.map₂ a).coeff)
    (unit : ∀ x, (F.mapId x).hom.coeff = (G.mapId x).hom.coeff)
    (comp : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z),
      (F.mapComp f g).hom.coeff = (G.mapComp f g).hom.coeff) : F = G := by
  obtain ⟨⟨⟨⟨X, f⟩, s⟩, _, _⟩, i, m, _, _, _, _, _⟩ := F
  obtain ⟨⟨⟨⟨Y, g⟩, t⟩, _, _⟩, j, n, _, _, _, _, _⟩ := G
  obtain rfl : X = Y := funext fun x => Surface.ext (ob x)
  obtain rfl : @f = @g := by funext _ _ u; exact Wire.ext (ar u)
  obtain rfl : @s = @t := by funext _ _ _ _ a; exact Cell.ext (cell a)
  obtain rfl : i = j := funext fun x => Iso.ext (Cell.ext (unit x))
  obtain rfl : @m = @n := by funext _ _ _ u v; exact Iso.ext (Cell.ext (comp u v))
  rfl

/-- A strict Gray monoid with generally many components and many loops. -/
def gray (A P : Type*) [AddCommGroup A] [AddCommGroup P] :
    Gray.MonoidStructure (Surface A P) where
  unit := vacuum
  tensor := tensor A P
  cubical := cubical
  assoc := labels_ext
    (fun x => add_assoc x.1.1.label x.1.2.label x.2.label)
    (fun f => add_assoc f.1.1.label f.1.2.label f.2.label)
    (fun a => mul_assoc a.1.1.coeff a.1.2.coeff a.2.coeff)
    (fun _ => show (1 : ℂ) * 1 * 1 * 1 * 1 = (1 * 1 * (1 * 1 * 1 * 1)) * 1 by simp)
    (fun _ _ => show (1 : ℂ) * 1 * 1 * 1 * 1 = (1 * 1 * (1 * 1 * 1 * 1)) * 1 by simp)
  left := labels_ext (fun x => zero_add x.label) (fun f => zero_add f.label)
    (fun a => one_mul a.coeff)
    (fun _ => show (1 : ℂ) * 1 * 1 = 1 by simp)
    (fun _ _ => show (1 : ℂ) * 1 * 1 = 1 by simp)
  right := labels_ext (fun x => add_zero x.label) (fun f => add_zero f.label)
    (fun a => mul_one a.coeff)
    (fun _ => show (1 : ℂ) * 1 * 1 = 1 by simp)
    (fun _ _ => show (1 : ℂ) * 1 * 1 = 1 by simp)

end CatLib.TwoCategory.Pairing
