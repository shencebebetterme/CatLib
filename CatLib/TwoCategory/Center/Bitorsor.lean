/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:07:11 +08:00
-/
module

public import CatLib.TwoCategory.Center.Crossing
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Algebra.Group.Opposite

/-! # Transport of the scalar center by a bitorsor

A `(G,H)`-bitorsor with a chosen point `p` identifies `G` with `H` by
`g • p = p • e(g)`. The transport to the second center relabels central
objects by `e` and pulls their cocycles back by `e.symm`. We check strict
inverses, the tensor pseudofunctor, the crossing 1-cells and their
pseudonaturality scalars. The scalar group `K` is unchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory Bicategory.Prod
set_option backward.isDefEq.respectTransparency false
variable {G H J K P : Type*} [Group G] [Group H] [Group J] [AddCommGroup K]

/-- Orbit equivalences for an explicitly supplied Mathlib torsor. -/
def orbit (t : Torsor G P) (p : P) : G ≃ P :=
  letI := t
  Equiv.smulConst p

/-- A left torsor and a right torsor with commuting actions. We store
the two structures explicitly since `Torsor` takes the group as an
output parameter. -/
structure Bitorsor (G H P : Type*) [Group G] [Group H] where
  /-- Simply transitive left action. -/
  left : Torsor G P
  /-- Simply transitive right action. -/
  right : Torsor Hᵐᵒᵖ P
  /-- The two actions commute. -/
  exchange (p : P) (g : G) (h : H) :
    orbit left (orbit right p (.op h)) g = orbit right (orbit left p g) (.op h)

namespace Bitorsor
variable (B : Bitorsor G H P) (p : P)

/-- The left orbit is an equivalence. -/
abbrev L (p : P) := orbit B.left p

/-- The right orbit is an equivalence. -/
def R (p : P) : H ≃ P := MulOpposite.opEquiv.trans (orbit B.right p)

theorem L_mul (g g' : G) : B.L p (g * g') = B.L (B.L p g') g :=
  letI := B.left
  mul_smul g g' p

theorem R_mul (h h' : H) : B.R p (h * h') = B.R (B.R p h) h' :=
  letI := B.right
  mul_smul (MulOpposite.op h') (MulOpposite.op h) p

theorem switch (g : G) (h : H) : B.L (B.R p h) g = B.R (B.L p g) h :=
  B.exchange p g h

/-- Isomorphism read off from a chosen point of a bitorsor. -/
def iso : G ≃* H where
  toEquiv := (B.L p).trans (B.R p).symm
  map_mul' g h := by
    apply (B.R p).injective
    change B.R p ((B.R p).symm (B.L p (g * h))) =
      B.R p ((B.R p).symm (B.L p g) * (B.R p).symm (B.L p h))
    rw [B.R_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply, B.L_mul,
      ← B.switch, Equiv.apply_symm_apply]

theorem iso_spec (g : G) : B.R p (B.iso p g) = B.L p g :=
  (B.R p).apply_symm_apply _

theorem iso_symm_spec (h : H) : B.L p ((B.iso p).symm h) = B.R p h :=
  (B.L p).apply_symm_apply _

/-- Moving the point by a right translation changes the group
isomorphism by an inner automorphism. -/
theorem iso_move (h : H) (g : G) :
    h * B.iso (B.R p h) g = B.iso p g * h := by
  apply (B.R p).injective
  rw [B.R_mul, B.R_mul, B.iso_spec, B.iso_spec, B.switch]

end Bitorsor

variable (e : G ≃* H)

/-- Transport the central label through a group isomorphism. -/
def sendCentral (z : Central (MonoidHom.id G)) : Central (MonoidHom.id H) :=
  ⟨e z.val, fun h => by
    obtain ⟨g, rfl⟩ := e.surjective h
    change e z.val * e g = e g * e z.val
    rw [← map_mul, ← map_mul, commute z g]⟩

/-- On scalar cocycles, transport is restriction along the inverse
group isomorphism together with the forward map on central labels. -/
def transport (K : Type*) [AddCommGroup K] : Z₁ G K ⥤ᵖ Z₁ H K :=
  pull id e.symm.toMonoidHom (sendCentral e)

variable {X X' Y Y' : Z₁ G K}
local notation "F" => transport e K

theorem transport_label (X : Z₁ G K) : ((F).obj X).label.val = e X.label.val := rfl

theorem transport_cell (X : Z₁ G K) (h k : H) :
    ((F).obj X).cell () () () h k = X.cell () () () (e.symm h) (e.symm k) := rfl

theorem transport_cmp (f : X ⟶ Y) (h : H) :
    ((F).map f).cmp () () h = f.cmp () () (e.symm h) := rfl

/-- Reversing the group isomorphism inverts transport on every cell
and on both pseudofunctor constraints. -/
theorem transport_inverse (K : Type*) [AddCommGroup K] :
    (transport e K).comp (transport e.symm K) = Pseudofunctor.id _ := by
  apply twist_ext
  · intro X
    apply Twist.ext
    · exact Subtype.ext (e.symm_apply_apply _)
    · funext i j k a b
      change X.cell i j k (e.symm (e a)) (e.symm (e b)) = _
      rw [e.symm_apply_apply, e.symm_apply_apply]
      rfl
  · intro X Y f
    funext i j a
    change f.cmp i j (e.symm (e a)) = _
    rw [e.symm_apply_apply]
    rfl
  · intros; rfl
  · intro; funext; exact zero_add _
  · intros; funext; exact zero_add _

/-- The tensor unit is preserved. -/
theorem transport_unit (K : Type*) [AddCommGroup K] :
    (transport e K).obj gray.unit = gray.unit :=
  Twist.ext (Subtype.ext (map_one e)) rfl

/-- The product is preserved on objects. -/
theorem transport_product (X Y : Z₁ G K) :
    (F).obj (product X Y) = product ((F).obj X) ((F).obj Y) :=
  Twist.ext (Subtype.ext (map_mul e X.label.val Y.label.val)) rfl

/-- Transport intertwines the two tensor pseudofunctors strictly. -/
theorem transport_tensor (K : Type*) [AddCommGroup K] :
    tensor.comp (transport e K) =
    (Gray.pair ((fst _ _).toPseudofunctor.comp (transport e K))
      ((snd _ _).toPseudofunctor.comp (transport e K))).comp tensor := by
  apply twist_ext
  · exact fun x => transport_product e x.1 x.2
  · intros; rfl
  · intros; rfl
  · intro; funext; change (0 : K) + 0 = (0 + 0 + (0 + 0)) + 0; simp
  · intros; funext; change (0 : K) + 0 = (0 + 0 + (0 + 0)) + 0; simp

/-- Recover a comparison by evaluating it at the forward images. -/
def restoreGauge (t : (F).obj X ⟶ (F).obj Y) : X ⟶ Y where
  point := Subtype.ext (e.injective (congrArg Subtype.val t.point))
  cmp i j g := t.cmp i j (e g)
  unit i := by rw [map_one, t.unit]
  square i j k a b := by
    rw [map_mul]
    have h := t.square i j k (e a) (e b)
    change X.cell i j k (e.symm (e a)) (e.symm (e b)) + _ =
      _ + Y.cell i j k (e.symm (e a)) (e.symm (e b)) at h
    rwa [e.symm_apply_apply, e.symm_apply_apply] at h

theorem transport_restoreGauge (t : (F).obj X ⟶ (F).obj Y) :
    (F).map (restoreGauge e t) = t := by
  apply Gauge.ext
  funext i j a
  exact congrArg (t.cmp i j) (e.apply_symm_apply a)

/-- Pullback is an equivalence on modifications between fixed comparisons. -/
def transportModifications (f g : X ⟶ Y) :
    (f ⟶ g) ≃ ((F).map f ⟶ (F).map g) where
  toFun := (F).map₂
  invFun t := ⟨t.app, fun i j a => by
    have h := t.natural i j (e a)
    change f.cmp i j (e.symm (e a)) + _ = _ + g.cmp i j (e.symm (e a)) at h
    rwa [e.symm_apply_apply] at h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transport is a biequivalence on the full 2-categories. -/
instance transport_isBiequivalence (K : Type*) [AddCommGroup K] :
    IsBiequivalence (transport e K) where
  onHom X Y := {
    full := ⟨fun {f g} s => ⟨(transportModifications e f g).symm s,
      (transportModifications e f g).apply_symm_apply s⟩⟩
    faithful := ⟨fun {f g _ _} h => (transportModifications e f g).injective h⟩
    essSurj := ⟨fun t => ⟨restoreGauge e t, ⟨eqToIso (transport_restoreGauge e t)⟩⟩⟩ }
  onObjects X := by
    refine ⟨(transport e.symm K).obj X, ?_⟩
    have h : (transport e K).obj ((transport e.symm K).obj X) = X :=
      congrArg (fun T : Z₁ H K ⥤ᵖ Z₁ H K => T.obj X) (transport_inverse e.symm K)
    rw [h]
    exact ⟨Bicategory.Equivalence.id _⟩

/-- The commutator cochain transforms by the same pullback as gauges. -/
theorem transport_commutator (X Y : Z₁ G K) (h : H) :
    commutator ((F).obj X) ((F).obj Y).label h = commutator X Y.label (e.symm h) := by
  rw [commutator, transport_cell, transport_cell, transport_label, e.symm_apply_apply]
  rfl

private theorem gauge_square {S T S' T' : Z₁ H K} (f : S ⟶ T) (g : S' ⟶ T')
    (p : S = S') (q : T = T') (h : f.cmp = g.cmp) :
    f ≫ eqToHom q = eqToHom p ≫ g := by
  subst S' T'
  rw [eqToHom_refl, eqToHom_refl, Strict.comp_id, Strict.id_comp]
  exact Gauge.ext h

/-- Preservation of the positive crossing as a square of 1-cells. -/
theorem transport_cross (X Y : Z₁ G K) :
    (F).map (cross X Y) ≫ eqToHom (transport_product e Y X) =
      eqToHom (transport_product e X Y) ≫ cross ((F).obj X) ((F).obj Y) :=
  gauge_square _ _ _ _ (by funext i j h; exact (transport_commutator e X Y h).symm)

/-- Preservation of the inverse crossing as well. -/
theorem transport_cross_reverse (X Y : Z₁ G K) :
    (F).map (Gauge.reverse (cross X Y)) ≫ eqToHom (transport_product e X Y) =
      eqToHom (transport_product e Y X) ≫ Gauge.reverse (cross ((F).obj X) ((F).obj Y)) :=
  gauge_square _ _ _ _ (by
    funext i j h
    exact congrArg Neg.neg (transport_commutator e X Y h).symm)

/-- The scalar of the image of the crossing's naturality cell is the
scalar of the naturality cell between the transported gauges. -/
theorem transport_slide (f : X ⟶ X') (g : Y ⟶ Y') :
    ((F).map₂Iso (positive.slide f g)).hom.app () =
      (positive.slide ((F).map f) ((F).map g)).hom.app () := by
  change f.cmp () () Y.label.val = f.cmp () () (e.symm (e Y.label.val))
  rw [e.symm_apply_apply]

/-- The inverse crossing carries the negative scalar of the opposite slide. -/
theorem transport_slide_reverse (f : X ⟶ X') (g : Y ⟶ Y') :
    ((F).map₂Iso (negative.slide f g)).hom.app () =
      (negative.slide ((F).map f) ((F).map g)).hom.app () := by
  change -g.cmp () () X.label.val = -g.cmp () () (e.symm (e X.label.val))
  rw [e.symm_apply_apply]

namespace Bitorsor
variable (B : Bitorsor G H P) (p : P)

/-- The center biequivalence induced by the pointed bitorsor. -/
def centers (K : Type*) [AddCommGroup K] : Biequivalence (Z₁ G K) (Z₁ H K) :=
  ⟨transport (B.iso p) K, inferInstance⟩

/-- The central label is independent of the choice of basepoint. -/
theorem label_independent (q : P) (X : Z₁ G K) :
    ((B.centers p K).functor.obj X).label = ((B.centers q K).functor.obj X).label := by
  obtain ⟨h, rfl⟩ := (B.R p).surjective q
  apply Subtype.ext
  apply mul_left_cancel (a := h)
  exact (commute (sendCentral (B.iso p) X.label) h).symm.trans
    (B.iso_move p h X.label.val).symm

end Bitorsor

/-- Two isomorphisms of gauges agree after transport if their endpoints,
comparison cochains and modification scalars agree. -/
theorem scalarIso_heq {A B C D : Z₁ H K} {f g : A ⟶ B} {u v : C ⟶ D}
    (i : f ≅ g) (j : u ≅ v) (p : A = C) (q : B = D)
    (hf : f.cmp = u.cmp) (hg : g.cmp = v.cmp) (h : i.hom.app () = j.hom.app ()) : HEq i j := by
  subst C D
  obtain rfl : f = u := Gauge.ext hf
  obtain rfl : g = v := Gauge.ext hg
  exact heq_of_eq (Iso.ext (Change.ext (funext fun _ => h)))

/-- The full naturality 2-isomorphism is preserved after identifying
the endpoints by tensor preservation. -/
theorem transport_slide_heq (f : X ⟶ X') (g : Y ⟶ Y') :
    HEq ((F).map₂Iso (positive.slide f g))
      (positive.slide ((F).map f) ((F).map g)) := by
  refine scalarIso_heq _ _ (transport_product e X Y) (transport_product e Y' X')
    ?_ ?_ (transport_slide e f g)
  · funext i j h
    exact congrArg ((f.cmp i j (e.symm h) + g.cmp i j (e.symm h)) + ·)
      (transport_commutator e X' Y' h).symm
  · funext i j h
    exact congrArg (· + (g.cmp i j (e.symm h) + f.cmp i j (e.symm h)))
      (transport_commutator e X Y h).symm

namespace Bitorsor
variable (B : Bitorsor G H P) (p q : P)

/-- The unique group element carrying the first basepoint to the second. -/
def displacement : G := (B.L p).symm q

theorem displacement_spec : B.L p (B.displacement p q) = q := (B.L p).apply_symm_apply _

theorem iso_symm_move (h : H) :
    (B.iso q).symm h * B.displacement p q = B.displacement p q * (B.iso p).symm h := by
  apply (B.L p).injective
  rw [B.L_mul, B.L_mul, B.displacement_spec, B.iso_symm_spec, B.iso_symm_spec,
    B.switch, B.displacement_spec]

/-- The cochain comparing conjugate pullbacks of a cocycle. -/
def shift (X : Z₁ G K) (h : H) : K :=
  X.cell () () () (B.displacement p q) ((B.iso p).symm h) -
    X.cell () () () ((B.iso q).symm h) (B.displacement p q)

/-- Three instances of the cocycle pentagon compare the two choices
of basepoint. The comparison is generally a nonzero cochain. -/
theorem shift_square (X : Z₁ G K) (a b : H) :
    X.cell () () () ((B.iso p).symm a) ((B.iso p).symm b) + B.shift p q X (a * b) =
      B.shift p q X a + B.shift p q X b +
        X.cell () () () ((B.iso q).symm a) ((B.iso q).symm b) := by
  have h := X.pentagon () () () () ((B.iso q).symm a) (B.displacement p q) ((B.iso p).symm b)
  have k := X.pentagon () () () () ((B.iso q).symm a) ((B.iso q).symm b) (B.displacement p q)
  rw [B.iso_symm_move] at h k
  unfold shift
  rw [map_mul, map_mul]
  linear_combination (norm := abel) h - k -
    X.pentagon () () () () (B.displacement p q) ((B.iso p).symm a) ((B.iso p).symm b)

/-- A change of basepoint identifies the two transported central objects. -/
def changePoint (X : Z₁ G K) :
    (B.centers p K).functor.obj X ⟶ (B.centers q K).functor.obj X where
  point := B.label_independent p q X
  cmp _ _ h := B.shift p q X h
  unit _ := by rw [shift, map_one, map_one, X.left, X.right, sub_zero]
  square _ _ _ a b := B.shift_square p q X a b

theorem changePoint_natural (f : X ⟶ Y) :
    (B.centers p K).functor.map f ≫ B.changePoint p q Y =
      B.changePoint p q X ≫ (B.centers q K).functor.map f := by
  apply Gauge.ext
  funext i j h
  cases i; cases j
  change f.cmp () () ((B.iso p).symm h) + B.shift p q Y h =
    B.shift p q X h + f.cmp () () ((B.iso q).symm h)
  have k := f.square () () () ((B.iso q).symm h) (B.displacement p q)
  rw [B.iso_symm_move] at k
  unfold shift
  linear_combination (norm := abel)
    k - f.square () () () (B.displacement p q) ((B.iso p).symm h)

/-- Pseudonatural independence of the point used for transport. -/
def move (K : Type*) [AddCommGroup K] :
    Pseudofunctor.StrongTrans (B.centers p K).functor (B.centers q K).functor where
  app := B.changePoint p q
  naturality f := Change.zeroIso (B.changePoint_natural p q f)
  naturality_naturality t := Change.ext (funext fun i =>
    show t.app i + 0 = 0 + t.app i by simp)
  naturality_id _ := Change.ext (funext fun _ =>
    show (0 : K) + 0 = 0 + (0 + 0) by simp)
  naturality_comp _ _ := Change.ext (funext fun _ =>
    show (0 : K) + 0 = 0 + (0 + (0 + (0 + (0 + 0)))) by simp)

/-- The components of the pseudonatural comparison are equivalences. -/
def moveEquivalence (X : Z₁ G K) :
    Bicategory.Equivalence ((B.centers p K).functor.obj X) ((B.centers q K).functor.obj X) :=
  ((B.move p q K).app X).equivalence

end Bitorsor

end CatLib.TwoCategory.HigherCenter
