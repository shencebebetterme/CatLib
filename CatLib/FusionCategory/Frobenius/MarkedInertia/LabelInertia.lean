/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:16:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.LabelCover
public import CatLib.FusionCategory.Frobenius.MarkedInertia.PointCharacter
public import CatLib.FusionCategory.Frobenius.AffineSpecialization

/-! # Lifting ordered curve inertia to a symmetry of the configuration field
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

open ColoredBraid Sphere ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] (M : Detectors.Frame (colorConstants w l) K)
    (Y : RootFrame (colorExtension w l))

local notation "𝕜" => AlgebraicClosure l

open RootFrame

variable {Y} {hn : (n:AlgebraicClosure l) ≠ 0}
    {p : ℕ} {F : Type} [Field F] {x : Ordered n l →+* F}
    {U : ValuationSubring (AlgebraicClosure F)} {t : Gal(AlgebraicClosure F/F)}
    {Z : Set (Form n)} {c : Form n → AlgebraicClosure l} {i : Choice (Form n)}
    (T : NormalExtension.Specialization (labelChart Y).π x (AlgebraicClosure F))

local notation "Ω" => AlgebraicClosure F

def pointOver : (colorExtension w l).S →+* Ω := T.point

theorem point_coordinate (a : Fin n) :
    pointOver T (Y.root a) = algebraMap F Ω (x (MvPolynomial.X a)) := by
  rw [← Y.ordered_X]
  exact T.above _

structure PlaceInertia (U : ValuationSubring Ω) (t : Gal(Ω/F)) : Prop where
  proper : U.comap (algebraMap F Ω) ≠ ⊤
  preserve : ∀ v, t v ∈ U ↔ v ∈ U
  small : ∀ v ∈ U, U.valuation (t v - v) < 1

theorem place_lift (curve : CurveField F) (nz : x (orderedDivisor w l) ≠ 0)
    (h : PlaceInertia U t) :
    ∃ b : Y.extension.G, (labelChart Y).π b = T.map t ∧
      Y.forget b ∈ (colorExtension w l).curveInertia (divisor w l) ∧
      ∀ s, pointOver T (Y.forget b • s) = t (pointOver T s) := by
  obtain ⟨b,e,m⟩ := T.lift t
  exact ⟨b,e,Y.forget_curve ⟨F,inferInstance,curve,x,T.point,U,t,nz,T.above,h.proper,
    h.preserve,h.small,m⟩,m⟩

theorem place_degree (curve : CurveField F) (nz : x (orderedDivisor w l) ≠ 0)
    (h : PlaceInertia U t) :
    (labelChart Y).d (T.map t) = 1 := by
  obtain ⟨b,e,m,_⟩ := place_lift T curve nz h
  rw [← e,(labelChart Y).degree,label_degree]
  exact (colorConstants w l).valuation_inertia _ (curve_valuation m)


theorem lift_ordered (b : (colorConstants w l).degree.ker) (m : b.val ∈ Y.perm.ker)
    (hn : (n:𝕜) ≠ 0) :
    ∃ g : Gal(K/(M.field Y hn)), M.deck Y (ordered (M.independent Y) hn g (colorPerm w)) = b := by
  obtain ⟨a,h⟩ := M.deck_onto Y b
  have f (j) : a.val (M.x Y j) = M.x Y j := by
    change a.val (M.j (Y.root j)) = _
    rw [← M.acts,h,← Y.act,show Y.perm b.val = 1 from m]
    rfl
  obtain ⟨g,rfl⟩ := restrict_ordered (M.independent Y) hn a f
  exact ⟨g,h⟩

theorem place_agrees (curve : CurveField F) (nz : x (orderedDivisor w l) ≠ 0)
    (h : PlaceInertia U t) (hn : (n:𝕜) ≠ 0) (p : ℕ)
    (a : (labelChart Y).B) (f : (labelChart Y).i a = T.map t) :
    labelTame Y p a ∈ (colorChart w l).tameMap p '' (colorChart w l).loops ⊤ ∧
    ∃ g : Gal(K/(M.field Y hn)), Agrees M Y hn (pointOver T) g t.toRingEquiv ∧
      tameDeck M Y p (ordered (M.independent Y) hn g (colorPerm w)) = labelTame Y p a := by
  obtain ⟨b,e,m,u⟩ := place_lift T curve nz h
  have d := (colorConstants w l).valuation_inertia _ (curve_valuation m)
  let y : (colorConstants w l).degree.ker := ⟨_,d⟩
  have q : (colorChart w l).π (Y.forget b) = (colorChart w l).i (forgetGeometric Y a) :=
    congrArg (forgetLabels Y) (e.trans f.symm)
  refine ⟨⟨_,⟨_,m,Subgroup.mem_top _,q⟩,rfl⟩,?_⟩
  obtain ⟨g,r⟩ := lift_ordered M (Y := Y) y (Y.ordered_mem b) hn
  refine ⟨g,fun s => ⟨_,?_,u s⟩,?_⟩
  · have e := M.acts Y (ordered (M.independent Y) hn g (colorPerm w)) s
    rw [r] at e
    exact e
  change (colorChart w l).tameMap p (Detectors.geometric _ (M.deck Y _)) = _
  rw [r]
  exact congrArg ((colorChart w l).tameMap p) ((colorChart w l).inclusion.injective q)

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
