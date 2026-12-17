/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:12:32 +08:00
-/
module

public import CatLib.TwoCategory.Center.Ambient
public import CatLib.TwoCategory.Gray.Braided.Half

/-! # Scalar cocycles as objects of the general Gray center

In the label bicategory with scalar 2-automorphisms, both pastings in
the center tetrahedron and the full expansion modification can be
evaluated on scalars. The crossing and all comparison isomorphisms
survive both directions of the classification. Adjunction witnesses
for the equivalences at each object can be chosen independently.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

variable {G K : Type*} [Group G] [AddCommGroup K]

namespace Point

omit [Group G] in
theorem grayRebase_app {x y z w : Point G K} {f g : x ⟶ y} {u v : z ⟶ w}
    (i : f ≅ g) (s : x = z) (t : y = w) (p : HEq f u) (q : HEq g v) :
    (Gray.Crossing.rebase i s t p q).hom.app () = i.hom.app () := by
  subst z w
  cases p
  cases q
  rfl

omit [Group G] in
theorem grayPaste_app {x x' y y' z z' : Point G K} {f : x ⟶ x'} {g : y ⟶ y'} {h : z ⟶ z'}
    {a : x ⟶ y} {a' : x' ⟶ y'} {b : y ⟶ z} {b' : y' ⟶ z'}
    (p : f ≫ a' ≅ a ≫ g) (q : g ≫ b' ≅ b ≫ h) :
    (Gray.Crossing.paste p q).hom.app () = p.hom.app () + q.hom.app () := by
  change 0 + (p.hom.app () + (0 + (q.hom.app () + 0))) = _
  simp

variable {x x' a a' b b' : Point G K} {s : CrossingAt x} {t : CrossingAt x'} {f : x ⟶ x'}
  (u : HalfCrossing.Squares (G := ambient G K) s t f) (g : a ⟶ a') (h : b ⟶ b')

theorem grayRight_app :
    (HalfCrossing.right (c := s) (d := t) (f := f) u g h).hom.app () = (u g).hom.app () := by
  change 0 + ((u g).hom.app () + (0 + 0) + 0) = _
  simp

theorem grayLeft_app :
    (HalfCrossing.left (c := s) (d := t) (f := f) u g h).hom.app () = (u h).hom.app () := by
  change 0 + (0 + 0 + (u h).hom.app () + 0) = _
  simp

/-- The general mixed square on a product has the sum of its two
component scalars, including for nontrivial comparison cochains. -/
theorem graySquare_app :
    (HalfCrossing.square (c := s) (d := t) (f := f) u g h).hom.app () =
      (u g).hom.app () + (u h).hom.app () := by
  unfold HalfCrossing.square
  simp only [grayRebase_app, grayPaste_app, grayLeft_app, grayRight_app]

/-- The full modification condition for maps of half-braidings reduces
to an equation on the underlying scalars at every pair of objects. -/
theorem compatible_iff (r : Comparisons s) (v : Comparisons t) :
    HalfCrossing.Compatible (c := s) (d := t) (f := f) u r v ↔
      ∀ y z : Point G K, (v y z).hom.app () + ((u (𝟙 y)).hom.app () + (u (𝟙 z)).hom.app ()) =
        (u (𝟙 ((ambient G K).obj y z))).hom.app () + (r y z).hom.app () := by
  have one (y z : Point G K) :
      (ambient G K).map (𝟙 y) (𝟙 z) = 𝟙 ((ambient G K).obj y z) := Subsingleton.elim _ _
  constructor
  · intro e y z
    have w := congrArg (fun i => Change.app (Iso.hom i) ()) (e (𝟙 y) (𝟙 z))
    change (v y z).hom.app () +
        (HalfCrossing.square (c := s) (d := t) (f := f) u (𝟙 y) (𝟙 z)).hom.app () =
      (u ((ambient G K).map (𝟙 y) (𝟙 z))).hom.app () + (r y z).hom.app () at w
    rwa [graySquare_app, one] at w
  · intro e y y' z z' p q
    obtain rfl : y = y' := Point.ext p.point
    obtain rfl : z = z' := Point.ext q.point
    obtain rfl : p = 𝟙 y := Subsingleton.elim _ _
    obtain rfl : q = 𝟙 z := Subsingleton.elim _ _
    apply Point.iso_ext
    change (v y z).hom.app () +
        (HalfCrossing.square (c := s) (d := t) (f := f) u (𝟙 y) (𝟙 z)).hom.app () =
      (u ((ambient G K).map (𝟙 y) (𝟙 z))).hom.app () + (r y z).hom.app ()
    rw [graySquare_app, one]
    exact e y z

end Point

namespace Comparisons

variable {x : Point G K} {s : CrossingAt x} (r : Comparisons s) (a b c : Point G K)

/-- Every comparison family on this ambient category satisfies the
expansion modification equation, since the crossing squares are identities. -/
theorem compatible :
    HalfCrossing.Compatible (c := s) (d := s) (f := 𝟙 x)
      (fun g => s.naturality g) r r := by
  rw [Point.compatible_iff]
  intro y z
  simp only [crossing_naturality, zero_add, add_zero]

/-- The two implementations of splitting off the last factor agree as isomorphisms. -/
theorem graySplitLast :
    HalfCrossing.splitLast (c := s) r a b c = splitLast r a b c := by
  apply Point.iso_ext
  rw [splitLast_app]
  unfold HalfCrossing.splitLast
  simp only [id_eq, Iso.trans_hom, Change.comp_app, Point.grayRebase_app]
  change _ + ((r a b).hom.app () + 0) = _
  rw [add_zero, add_comm]

/-- The same comparison for splitting off the first factor. -/
theorem graySplitFirst :
    HalfCrossing.splitFirst (c := s) r a b c = splitFirst r a b c := by
  apply Point.iso_ext
  rw [splitFirst_app]
  unfold HalfCrossing.splitFirst
  simp only [Iso.trans_hom, Change.comp_app, Point.grayRebase_app]
  change _ + (0 + (r b c).hom.app ()) = _
  rw [zero_add, add_comm]

end Comparisons

/-- The normalized objects of the general center in this scalar example. -/
abbrev Normalized (G K : Type*) [Group G] [AddCommGroup K] :=
  {C : CenterObject (ambient G K) // C.half.UnitNormalized}

/-- Supply adjoint equivalences to the ambient half-braiding. The
modification and tetrahedron are the full equations of the Gray center. -/
def AmbientCentral.realize (C : AmbientCentral G K) : CenterObject (ambient G K) where
  obj := C.obj
  half := {
    crossing := C.crossing
    component := fun y => (C.crossing.app y).equivalence
    component_hom _ := rfl
    expand := C.compare
    natural := Comparisons.compatible C.compare
    tetrahedron := fun a b c => by
      rw [Comparisons.graySplitLast, Comparisons.graySplitFirst]
      exact C.pentagon a b c }

theorem AmbientCentral.normalized (C : AmbientCentral G K) : C.realize.half.UnitNormalized :=
  ⟨Subsingleton.elim _ _, C.left, C.right⟩

/-- Keep the object, the entire pseudonatural crossing and all comparison
isomorphisms, dropping only the auxiliary adjunction data. -/
def ofNormalized (C : Normalized G K) : AmbientCentral G K where
  obj := C.val.obj
  crossing := C.val.half.crossing
  compare := C.val.half.expand
  left := C.property.left
  right := C.property.right
  pentagon a b c := by
    rw [← Comparisons.graySplitLast, ← Comparisons.graySplitFirst]
    exact C.val.half.tetrahedron a b c

/-- The normalized general central object attached to a labeled cocycle. -/
def realizeCenter (X : Z₁ G K) : Normalized G K :=
  ⟨(toAmbient X).realize, (toAmbient X).normalized⟩

/-- Extract the central group element and the normalized cocycle from a
general center object, evaluating its product comparison at each pair. -/
def extractCenter (C : Normalized G K) : Z₁ G K :=
  (ofNormalized C).extract

@[simp] theorem extract_realize (X : Z₁ G K) : extractCenter (realizeCenter X) = X :=
  (ambientEquiv G K).left_inv X

/-- Reconstructing from the cocycle recovers the entire underlying
half-braiding, including its pseudonatural transformation. -/
@[simp] theorem realize_extract (C : Normalized G K) :
    ofNormalized (realizeCenter (extractCenter C)) = ofNormalized C :=
  (ambientEquiv G K).right_inv (ofNormalized C)

theorem realize_extract_obj (C : Normalized G K) :
    (realizeCenter (extractCenter C)).val.obj = C.val.obj :=
  congrArg AmbientCentral.obj (realize_extract C)

theorem realize_extract_crossing (C : Normalized G K) :
    HEq (realizeCenter (extractCenter C)).val.half.crossing C.val.half.crossing :=
  congr_arg_heq AmbientCentral.crossing (realize_extract C)

theorem realize_extract_expand (C : Normalized G K) :
    HEq (realizeCenter (extractCenter C)).val.half.expand C.val.half.expand :=
  congr_arg_heq AmbientCentral.compare (realize_extract C)

/-- Identify two normalized objects when their underlying half-braidings
agree, allowing the witnesses of adjoint equivalence to differ. -/
def sameHalfBraiding (G K : Type*) [Group G] [AddCommGroup K] : Setoid (Normalized G K) :=
  Setoid.ker ofNormalized

/-- Classification of normalized objects of the general center modulo
the choice of adjunction witnesses, before quotienting by any gauge. -/
def centerClassification (G K : Type*) [Group G] [AddCommGroup K] :
    Z₁ G K ≃ Quotient (sameHalfBraiding G K) where
  toFun X := Quotient.mk _ (realizeCenter X)
  invFun := Quotient.lift extractCenter fun _ _ h => congrArg AmbientCentral.extract h
  left_inv := extract_realize
  right_inv q := Quotient.inductionOn q fun C => Quotient.sound (realize_extract C)

namespace Point

omit [Group G] in
private theorem iso_heq {a b : Point G K} {f g h k : a ⟶ b} {i : f ≅ g} {j : h ≅ k}
    (w : i.hom.app () = j.hom.app ()) : HEq i j := by
  obtain rfl : f = h := Subsingleton.elim _ _
  obtain rfl : g = k := Subsingleton.elim _ _
  exact heq_of_eq (Point.iso_ext w)

local notation "M" => ambient G K
theorem along_app {x x' x'' y y' y'' : Point G K}
    (f : x ⟶ x') (g : y ⟶ y') (h : x' ⟶ x'') (k : y' ⟶ y'')
    {a : (M).obj x y ⟶ (M).obj y x} {b : (M).obj x' y' ⟶ (M).obj y' x'}
    {d : (M).obj x'' y'' ⟶ (M).obj y'' x''}
    (u : (M).map f g ≫ b ≅ a ≫ (M).map g f) (v : (M).map h k ≫ d ≅ b ≫ (M).map k h) :
    (Gray.Crossing.along (G := M) f g h k u v).hom.app () = v.hom.app () + u.hom.app () := by
  change 0 + (0 + (v.hom.app () + (0 + (u.hom.app () + (0 + (0 + (0 + 0))))))) = _
  simp

end Point

section Gauges

variable {X Y : Z₁ G K}

/-- Comparison cochains act by mixed squares on arbitrary ambient arrows. -/
def realizeGauge (f : X ⟶ Y) : (realizeCenter X).val.Hom (realizeCenter Y).val where
  hom := (forgetAmbient G K).map f
  slide {a b} _ := scalarIso (Subsingleton.elim _ _) (f.cmp () () a.label)
  second {a b} g := by
    apply Point.iso_heq
    rw [Point.along_app]
    change f.cmp () () a.label = f.cmp () () b.label + 0
    rw [g.point, add_zero]
  first {a b} g := by
    apply Point.iso_heq
    rw [Point.along_app]
    exact (zero_add _).symm
  natural {a b g k} η := by
    apply Change.ext
    funext i
    change 0 + η.app i + f.cmp () () a.label = f.cmp () () a.label + (η.app i + 0)
    rw [zero_add, add_zero, add_comm]
  expansion := by
    rw [Point.compatible_iff]
    intro a b
    change Y.cell () () () a.label b.label + (f.cmp () () a.label + f.cmp () () b.label) =
      f.cmp () () (a.label * b.label) + X.cell () () () a.label b.label
    rw [add_comm, ← f.square, add_comm]

variable (F : (realizeCenter X).val.Hom (realizeCenter Y).val)

def gaugeValue (a : Point G K) : K := (F.app a).hom.app ()

theorem gaugeValue_square (a b : G) :
    X.cell () () () a b + gaugeValue F (trivial (a * b)) =
      gaugeValue F (trivial a) + gaugeValue F (trivial b) + Y.cell () () () a b := by
  have e := (Point.compatible_iff F.slide _ _).mp F.expansion (trivial a) (trivial b)
  have p : (ambient G K).obj (trivial a) (trivial b) = trivial (a * b) := Point.ext rfl
  change Y.cell () () () a b + (gaugeValue F (trivial a) + gaugeValue F (trivial b)) =
    gaugeValue F ((ambient G K).obj (trivial a) (trivial b)) + X.cell () () () a b at e
  rw [p, add_comm, add_comm _ (X.cell _ _ _ _ _)] at e
  exact e.symm

/-- The comparison at the unit is forced by expansion at the pair of units. -/
theorem gaugeValue_unit : gaugeValue F (trivial 1) = 0 := by
  have e := gaugeValue_square F 1 1
  rw [one_mul, X.left, Y.left, zero_add, add_zero] at e
  exact add_left_cancel ((add_zero _).trans e).symm

/-- Recover a gauge from a general morphism of central objects. -/
def extractGauge : X ⟶ Y where
  point := Subtype.ext F.hom.point
  cmp _ _ a := gaugeValue F (trivial a)
  unit _ := gaugeValue_unit F
  square _ _ _ := gaugeValue_square F

@[simp] theorem extract_realizeGauge (f : X ⟶ Y) : extractGauge (realizeGauge f) = f :=
  Gauge.ext rfl

private theorem hom_ext {a b : CenterObject (ambient G K)} {p q : a.Hom b}
    (h : ∀ i, (p.app i).hom.app () = (q.app i).hom.app ()) : p = q := by
  obtain ⟨f,u,_,_,_,_⟩ := p
  obtain ⟨g,v,_,_,_,_⟩ := q
  obtain rfl : f = g := Subsingleton.elim _ _
  obtain rfl : @u = @v := by
    funext i j w
    obtain rfl : i = j := Point.ext w.point
    obtain rfl : w = 𝟙 i := Subsingleton.elim _ _
    exact Point.iso_ext (h i)
  rfl

@[simp] theorem realize_extractGauge : realizeGauge (extractGauge F) = F := by
  apply hom_ext
  intro a
  change gaugeValue F (trivial a.label) = gaugeValue F a
  rw [show (trivial a.label : Point G K) = a from Point.ext rfl]

variable {f g : X ⟶ Y}

/-- Lift a scalar modification to a modification between the corresponding
general center arrows. -/
def realizeCell (s : f ⟶ g) : realizeGauge f ⟶ realizeGauge g where
  cell := (forgetAmbient G K).map₂ s
  natural {a b} u := by
    apply Change.ext
    funext i
    cases i
    change s.app () + 0 + g.cmp () () a.label = f.cmp () () a.label + (0 + s.app ())
    rw [zero_add, add_zero, s.natural]

/-- Every compatible ambient 2-cell gives a scalar modification. -/
def extractCell (s : realizeGauge f ⟶ realizeGauge g) : f ⟶ g where
  app _ := s.cell.app ()
  natural _ _ a := by
    have h := congrArg (fun m => Change.app m ()) (s.natural (𝟙 (trivial a : Point G K)))
    change s.cell.app () + 0 + g.cmp () () a = f.cmp () () a + (0 + s.cell.app ()) at h
    rw [zero_add, add_zero] at h
    exact h.symm

/-- The local comparison on all central arrows and their modifications. -/
def realizeHom (X Y : Z₁ G K) :
    (X ⟶ Y) ⥤ (realizeCenter X).val.Hom (realizeCenter Y).val where
  obj := realizeGauge
  map := realizeCell
  map_id _ := CenterObject.Change.ext rfl
  map_comp _ _ := CenterObject.Change.ext rfl

def realizeHomFullyFaithful (X Y : Z₁ G K) : (realizeHom X Y).FullyFaithful where
  preimage := extractCell
  preimage_map _ := Change.ext (funext fun _ => rfl)
  map_preimage _ := CenterObject.Change.ext (Change.ext (funext fun _ => rfl))

instance realizeHom_isEquivalence (X Y : Z₁ G K) : (realizeHom X Y).IsEquivalence where
  full := (realizeHomFullyFaithful X Y).full
  faithful := (realizeHomFullyFaithful X Y).faithful
  essSurj := ⟨fun t => ⟨extractGauge t, ⟨eqToIso (realize_extractGauge t)⟩⟩⟩

/-- The entire hom category of any two realized objects agrees with
the general center hom category, including its modification equations. -/
def localEquivalence (X Y : Z₁ G K) :
    (X ⟶ Y) ≌ (realizeCenter X).val.Hom (realizeCenter Y).val :=
  (realizeHom X Y).asEquivalence

end Gauges

namespace Normalized
variable (C D : Normalized G K)

/-- Restore the original choices of adjunction witnesses on the endpoints.
The underlying 1-cells, mixed squares and modifications stay unchanged. -/
def restore : (ofNormalized C).realize.Hom (ofNormalized D).realize ⥤ C.val.Hom D.val where
  obj f := ⟨f.hom, f.slide, f.second, f.first, f.natural, f.expansion⟩
  map η := ⟨η.cell, η.natural⟩
  map_id _ := CenterObject.Change.ext rfl
  map_comp _ _ := CenterObject.Change.ext rfl

instance restore_isEquivalence : (restore C D).IsEquivalence where
  full := ⟨fun {_ _} η => ⟨⟨η.cell, η.natural⟩, rfl⟩⟩
  faithful := ⟨fun {f g _ _} h => CenterObject.Change.ext
    (congrArg (fun η : (restore C D).obj f ⟶ (restore C D).obj g => η.cell) h)⟩
  essSurj := ⟨fun f => ⟨⟨f.hom, f.slide, f.second, f.first, f.natural, f.expansion⟩,
    ⟨Iso.refl f⟩⟩⟩

/-- Local equivalence for **arbitrary** normalized general center objects.
Neither endpoint requires a preferred choice of adjoint equivalences. -/
def homEquivalence : (extractCenter C ⟶ extractCenter D) ≌ C.val.Hom D.val := by
  have e := localEquivalence (extractCenter C) (extractCenter D)
  change (extractCenter C ⟶ extractCenter D) ≌
    (ofNormalized (realizeCenter (extractCenter C))).realize.Hom
      (ofNormalized (realizeCenter (extractCenter D))).realize at e
  rw [realize_extract, realize_extract] at e
  exact e.trans (restore C D).asEquivalence

end Normalized

end CatLib.TwoCategory.HigherCenter
