/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:00:10 +08:00
-/
module

public import CatLib.TwoCategory.Center.Tensor
public import CatLib.TwoCategory.Center.Comparison
public import CatLib.TwoCategory.Gray.Algebra.Tensor
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-! # The ambient Gray monoid and its scalar half-braidings

The Gray monoid on the labels of a group `G` has only identity
1-morphisms and a full additive group `K` of 2-automorphisms at each
identity. A central label gives a pseudonatural crossing. A normalized
2-cocycle supplies the 2-isomorphisms comparing a crossing of a product
with the two successive crossings. The cocycle identity is the equality
of the two ways of iterating that comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

/-- The ambient objects, before passing to the center. -/
abbrev Point (G K : Type*) [AddCommGroup K] := Twist Unit Unit K G

variable {G K : Type*} [Group G] [AddCommGroup K]

/-- The cubical tensor multiplies labels and adds the two scalar cells. -/
abbrev ambient (G K : Type*) [Group G] [AddCommGroup K] :
    Gray.MonoidStructure (Point G K) := gray

namespace Point
variable {a b c : Point G K}

omit [Group G] in
theorem ext (h : a.label = b.label) : a = b :=
  Twist.ext h (by
    funext i j k x y
    cases i; cases j; cases k; cases x; cases y
    exact (a.left () () ()).trans (b.left () () ()).symm)

/-- The object label is the only object datum. -/
def labels (G K : Type*) [Group G] [AddCommGroup K] : Point G K ≃ G where
  toFun := Twist.label
  invFun := trivial
  left_inv _ := ext rfl
  right_inv _ := rfl

omit [Group G] in
theorem hom_iff : Nonempty (a ⟶ b) ↔ a.label = b.label :=
  ⟨fun ⟨f⟩ => f.point, fun h => ⟨eqToHom (ext h)⟩⟩

instance (a b : Point G K) : Subsingleton (a ⟶ b) where
  allEq f g := Gauge.ext (by
    funext i j x
    cases i; cases j; cases x
    exact (f.unit ()).trans (g.unit ()).symm)

/-- A 2-cell is freely specified by its scalar. -/
def scalars (f g : a ⟶ b) : (f ⟶ g) ≃ K where
  toFun t := t.app ()
  invFun k := (scalarIso (Subsingleton.elim f g) k).hom
  left_inv _ := Change.ext (funext fun _ => rfl)
  right_inv _ := rfl

omit [Group G] in
theorem iso_ext {f g : a ⟶ b} {s t : f ≅ g} (h : s.hom.app () = t.hom.app ()) : s = t :=
  Iso.ext (Change.ext (funext fun _ => h))

theorem tensor_scalar {f g : a ⟶ b} {c d : Point G K} {p q : c ⟶ d}
    (s : f ⟶ g) (t : p ⟶ q) :
    ((ambient G K).tensor.map₂ (a := (a,c)) (b := (b,d)) (f := (f,p)) (g := (g,q))
      (s ×ₘ t)).app () = s.app () + t.app () := rfl

end Point

local notation "M" => ambient G K

/-- A strong transformation between the actual two partial tensor functors. -/
abbrev CrossingAt (x : Point G K) :=
  Pseudofunctor.StrongTrans ((M).tensoringLeft x).toPseudofunctor
    ((M).tensoringRight x).toPseudofunctor

/-- The forgetful pseudofunctor restricts the scalar data to the
trivial subgroup. This retains the underlying modification scalar. -/
def forgetAmbient (G K : Type*) [Group G] [AddCommGroup K] :
    Z₁ G K ⥤ᵖ Point G K :=
  pull id (1 : Unit →* G) Subtype.val

/-- The underlying ambient object of a central object. -/
abbrev underlying (X : Z₁ G K) : Point G K := (forgetAmbient G K).obj X

/-- The scalar center gives a pseudonatural crossing of its underlying
object past any object of the ambient monoid. -/
def halfBraiding (X : Z₁ G K) : CrossingAt (underlying X) where
  app a := eqToHom (Point.ext (X.label.property a.label))
  naturality _ := scalarIso (Subsingleton.elim _ _) 0
  naturality_naturality t := by
    apply Change.ext
    funext i
    change 0 + t.app i + 0 = 0 + (t.app i + 0)
    exact add_assoc _ _ _
  naturality_id _ := by
    apply Change.ext
    funext i
    change (0 : K) + (0 + 0 + 0) = 0 + 0 + 0 + (0 + 0)
    simp
  naturality_comp _ _ := by
    apply Change.ext
    funext i
    change (0 : K) + (0 + 0 + 0) = 0 + 0 + 0 + (0 + (0 + (0 + (0 + 0))))
    simp

/-- Each component of a half-braiding is an equivalence in the ambient bicategory. -/
def halfEquivalence (X : Z₁ G K) (a : Point G K) :
    Bicategory.Equivalence ((M).obj (underlying X) a) ((M).obj a (underlying X)) :=
  ((halfBraiding X).app a).equivalence

variable {x : Point G K}

/-- First cross `x` with `a`, then with `b`, rebracketing by the strict
associativity equality of the tensor pseudofunctor. -/
abbrev successive (s : CrossingAt x) (a b : Point G K) :
    (M).obj x ((M).obj a b) ⟶ (M).obj ((M).obj a b) x :=
  eqToHom ((M).assoc_obj x a b).symm ≫ (M).R (s.app a) b ≫
    (M).α a x b ≫ (M).L a (s.app b) ≫ eqToHom ((M).assoc_obj a b x).symm

/-- All the comparison 2-isomorphisms attached to a crossing. -/
abbrev Comparisons (s : CrossingAt x) :=
  ∀ a b : Point G K, s.app ((M).obj a b) ≅ successive s a b

/-- The comparison 2-cell for the product `a ⊗ b` carries precisely the
scalar specified by the central object. -/
def halfHexagon (X : Z₁ G K) : Comparisons (halfBraiding X) :=
  fun a b => scalarIso (Subsingleton.elim _ _) (X.cell () () () a.label b.label)

namespace Point
variable {a b a' b' : Point G K} {f g : a ⟶ b} {f' g' : a' ⟶ b'}

/-- Reassociate a 2-isomorphism. Once its boundary objects agree the
boundary arrows have a unique identification. -/
def rebase (i : f ≅ g) (p : a = a') (q : b = b') : f' ≅ g' := by
  subst a' b'
  exact eqToIso (Subsingleton.elim _ _) ≪≫ i ≪≫ eqToIso (Subsingleton.elim _ _)

omit [Group G] in
theorem rebase_app (i : f ≅ g) (p : a = a') (q : b = b') :
    (rebase (f' := f') (g' := g') i p q).hom.app () = i.hom.app () := by
  subst a' b'
  simp [rebase]

end Point

/-- All naturality comparisons are identities, including for crossings
other than the one constructed above. Every 1-cell is an identity and
the pseudonatural unit law forces its comparison scalar to vanish. -/
theorem crossing_naturality (s : CrossingAt x) {a b : Point G K} (f : a ⟶ b) :
    (s.naturality f).hom.app () = 0 := by
  obtain rfl : a = b := Point.ext f.point
  obtain rfl : f = 𝟙 a := Subsingleton.elim _ _
  have h := congrArg (fun t => Change.app t ()) (s.naturality_id a)
  change (s.naturality (𝟙 a)).hom.app () + (0 + 0 + 0) = 0 + 0 + 0 + (0 + 0) at h
  simpa using h

/-- The crossing itself is unique. The comparison for products can vary. -/
theorem crossing_unique (s t : CrossingAt x) : s = t := by
  have hs := @crossing_naturality G K _ _ x s
  have ht := @crossing_naturality G K _ _ x t
  obtain ⟨a, b, _, _, _⟩ := s
  obtain ⟨c, d, _, _, _⟩ := t
  obtain rfl : a = c := funext fun _ => Subsingleton.elim _ _
  obtain rfl : @b = @d := by
    funext i j f
    exact Point.iso_ext ((hs f).trans (ht f).symm)
  rfl

variable {s : CrossingAt x}

/-- Naturality of the comparison in its two inputs. All arrows of the
ambient bicategory are identities after identifying their endpoints.
The pseudonaturality cells in the boundary are zero by
`crossing_naturality`. -/
theorem comparison_natural (h : Comparisons s) {a a' b b' : Point G K}
    (f : a ⟶ a') (g : b ⟶ b') :
    Point.rebase (h a b)
      (congrArg ((M).obj x) (congrArg₂ (M).obj (Point.ext f.point) (Point.ext g.point)))
      (congrArg (fun z => (M).obj z x)
        (congrArg₂ (M).obj (Point.ext f.point) (Point.ext g.point))) = h a' b' := by
  apply Point.iso_ext
  rw [Point.rebase_app, Point.ext f.point, Point.ext g.point]

namespace Comparisons
variable (h : Comparisons s) (a b c : Point G K)

/-- Expand the crossing with `a ⊗ b ⊗ c` into three successive crossings. -/
abbrev full (s : CrossingAt x) (a b c : Point G K) :=
  eqToHom ((M).assoc_obj x ((M).obj a b) c).symm ≫ (M).R (successive s a b) c ≫
    (M).α ((M).obj a b) x c ≫ (M).L ((M).obj a b) (s.app c) ≫
    eqToHom ((M).assoc_obj ((M).obj a b) c x).symm

/-- Split off the last factor and cross the first two separately. -/
def splitLast :
    s.app ((M).obj ((M).obj a b) c) ≅ full s a b c :=
  h ((M).obj a b) c ≪≫
    Point.rebase (whiskerRightIso (((M).tensoringRight c).map₂Iso (h a b))
      ((M).α ((M).obj a b) x c ≫ (M).L ((M).obj a b) (s.app c)))
      ((M).assoc_obj x ((M).obj a b) c) ((M).assoc_obj ((M).obj a b) c x).symm

/-- Split off the first factor and then split the other two. -/
def splitFirst :
    s.app ((M).obj ((M).obj a b) c) ≅ full s a b c := by
  let i : s.app ((M).obj a ((M).obj b c)) ≅
      eqToHom ((M).assoc_obj x a ((M).obj b c)).symm ≫
      (M).R (s.app a) ((M).obj b c) ≫ (M).α a x ((M).obj b c) ≫
      (M).L a (successive s b c) ≫ eqToHom ((M).assoc_obj a ((M).obj b c) x).symm :=
    h a ((M).obj b c) ≪≫
      Point.rebase (whiskerLeftIso ((M).R (s.app a) ((M).obj b c) ≫ (M).α a x ((M).obj b c))
        (((M).tensoringLeft a).map₂Iso (h b c)))
        ((M).assoc_obj x a ((M).obj b c)) ((M).assoc_obj a ((M).obj b c) x).symm
  exact Point.rebase i (congrArg ((M).obj x) ((M).assoc_obj a b c).symm)
    (congrArg (fun z => (M).obj z x) ((M).assoc_obj a b c).symm)

theorem splitLast_app :
    (splitLast h a b c).hom.app () =
      (h a b).hom.app () + (h ((M).obj a b) c).hom.app () := by
  unfold splitLast
  rw [Iso.trans_hom, Change.comp_app, Point.rebase_app]
  change _ + ((h a b).hom.app () + 0) = _
  rw [add_zero, add_comm]

theorem splitFirst_app :
    (splitFirst h a b c).hom.app () =
      (h b c).hom.app () + (h a ((M).obj b c)).hom.app () := by
  unfold splitFirst
  rw [Point.rebase_app, Iso.trans_hom, Change.comp_app, Point.rebase_app]
  change _ + (0 + (h b c).hom.app ()) = _
  rw [zero_add, add_comm]

end Comparisons

open Comparisons

omit [Group G] in
theorem Point.identity_iff {a b : Point G K} {f g : a ⟶ b} (i : f ≅ g) :
    Gray.IsIdentity i ↔ i.hom.app () = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact Change.transport p _
  · intro h
    refine ⟨Subsingleton.elim _ _, Point.iso_ext ?_⟩
    simp [h]

/-- The cocycle pentagon gives equality between the two pastings of
comparison 2-isomorphisms in the ambient bicategory. -/
theorem halfHexagon_pentagon (X : Z₁ G K) (a b c : Point G K) :
    splitLast (halfHexagon X) a b c = splitFirst (halfHexagon X) a b c := by
  apply Point.iso_ext
  rw [splitLast_app, splitFirst_app]
  exact X.pentagon () () () () a.label b.label c.label

/-- A normalized half-braiding expressed entirely in the ambient bicategory.
Every component of the crossing is an equivalence by `Gauge.equivalence`.
Naturality of the comparisons is automatic by `comparison_natural`. -/
structure AmbientCentral (G K : Type*) [Group G] [AddCommGroup K] where
  /-- The underlying object. -/
  obj : Point G K
  /-- The pseudonatural crossing of the two partial tensor functors. -/
  crossing : CrossingAt obj
  /-- Comparison with two successive crossings. -/
  compare : Comparisons crossing
  /-- Crossing a product with the first factor trivial. -/
  left (a : Point G K) : Gray.IsIdentity (compare (ambient G K).unit a)
  /-- Crossing a product with the second factor trivial. -/
  right (a : Point G K) : Gray.IsIdentity (compare a (ambient G K).unit)
  /-- Expanding a triple product in the two orders agrees. -/
  pentagon (a b c : Point G K) : splitLast compare a b c = splitFirst compare a b c

/-- Read the cocycle data as a normalized ambient half-braiding. -/
def toAmbient (X : Z₁ G K) : AmbientCentral G K where
  obj := underlying X
  crossing := halfBraiding X
  compare := halfHexagon X
  left a := (Point.identity_iff _).2 (X.left () () a.label)
  right a := (Point.identity_iff _).2 (X.right () () a.label)
  pentagon := halfHexagon_pentagon X

namespace AmbientCentral
variable (C : AmbientCentral G K)

/-- The scalar of the comparison for two ambient objects. -/
def value (a b : Point G K) := (C.compare a b).hom.app ()

/-- Centrality in the group follows from the existence of each
component of the crossing. -/
theorem central (g : G) : C.obj.label * g = g * C.obj.label :=
  (C.crossing.app (trivial g)).point

/-- The only nontrivial numerical equation is read off from the two
pasting diagrams. -/
theorem cocycle (a b c : Point G K) :
    C.value a b + C.value ((M).obj a b) c = C.value b c + C.value a ((M).obj b c) := by
  unfold value
  rw [← splitLast_app, ← splitFirst_app, C.pentagon]

/-- Reconstruct a labeled cocycle from the crossing and its comparisons. -/
def extract : Z₁ G K where
  label := ⟨C.obj.label, C.central⟩
  cell _ _ _ a b := C.value (trivial a) (trivial b)
  left _ _ a := (Point.identity_iff _).1 (C.left (trivial a))
  right _ _ a := (Point.identity_iff _).1 (C.right (trivial a))
  pentagon _ _ _ _ a b c := by
    have mul (u v : G) : (M).obj (trivial u) (trivial v) = trivial (u * v) :=
      Point.ext rfl
    rw [← mul a b, ← mul b c]
    exact C.cocycle _ _ _

/-- An underlying object and the scalar at every product determine the
entire normalized half-braiding, including its strong transformation. -/
theorem ext {C D : AmbientCentral G K} (e : C.obj = D.obj)
    (v : ∀ a b, C.value a b = D.value a b) : C = D := by
  obtain ⟨x, s, h, _, _, _⟩ := C
  obtain ⟨y, t, k, _, _, _⟩ := D
  obtain rfl : x = y := e
  obtain rfl : s = t := crossing_unique s t
  obtain rfl : h = k := funext fun a => funext fun b => Point.iso_ext (v a b)
  rfl

end AmbientCentral

/-- Object classification by normalized scalar cocycles. This is an
equivalence with actual half-braidings, retaining the comparison at
every pair of objects. The 1- and 2-cells in `Z₁ G K` are comparisons
and modifications of these scalar data. -/
def ambientEquiv (G K : Type*) [Group G] [AddCommGroup K] :
    Z₁ G K ≃ AmbientCentral G K where
  toFun := toAmbient
  invFun := AmbientCentral.extract
  left_inv X := by
    apply Twist.ext
    · exact Subtype.ext rfl
    · funext i j k a b
      rfl
  right_inv C := AmbientCentral.ext (Point.ext rfl) (by
    intro a b
    change C.value (trivial a.label) (trivial b.label) = _
    rw [show (trivial a.label : Point G K) = a from Point.ext rfl,
      show (trivial b.label : Point G K) = b from Point.ext rfl])

section Gauges

variable {X Y : Z₁ G K}
local notation "U" => forgetAmbient G K

/-- The crossing square of a morphism of central objects is a genuine
ambient 2-isomorphism with scalar given by the comparison cochain. -/
def centralSquare (f : X ⟶ Y) (a : Point G K) :
    (M).R ((U).map f) a ≫ (halfBraiding Y).app a ≅
      (halfBraiding X).app a ≫ (M).L a ((U).map f) :=
  scalarIso (Subsingleton.elim _ _) (f.cmp () () a.label)

theorem centralSquare_unit (f : X ⟶ Y) : Gray.IsIdentity (centralSquare f (M).unit) :=
  (Point.identity_iff _).2 (f.unit ())

/-- Compatibility with comparison for a tensor product, evaluated in
the faithful scalar coordinates of `Point.scalars`. -/
theorem centralSquare_compare (f : X ⟶ Y) (a b : Point G K) :
    (halfHexagon X a b).hom.app () + (centralSquare f ((M).obj a b)).hom.app () =
      (centralSquare f a).hom.app () + (centralSquare f b).hom.app () +
        (halfHexagon Y a b).hom.app () :=
  f.square () () () a.label b.label

/-- A modification intertwines the two crossing squares, on the nose
as a square of 2-cells in the ambient bicategory. -/
theorem centralSquare_modification {f g : X ⟶ Y} (m : f ⟶ g) (a : Point G K) :
    ((M).tensoringRight a).map₂ ((U).map₂ m) ▷ (halfBraiding Y).app a ≫
      (centralSquare g a).hom =
    (centralSquare f a).hom ≫ (halfBraiding X).app a ◁
      ((M).tensoringLeft a).map₂ ((U).map₂ m) := by
  apply Change.ext
  funext i
  cases i
  change m.app () + 0 + g.cmp () () a.label = f.cmp () () a.label + (0 + m.app ())
  rw [zero_add, add_zero, m.natural]

/-- On every hom category the forgetful functor is faithful. -/
instance forgetAmbient_faithful (X Y : Z₁ G K) :
    ((U).mapFunctor X Y).Faithful where
  map_injective {f g} {_ _} h := Change.ext (funext fun i =>
    congrArg (fun m : (U).map f ⟶ (U).map g => m.app i) h)

end Gauges

end CatLib.TwoCategory.HigherCenter
