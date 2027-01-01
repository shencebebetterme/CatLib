/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:16:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.LabelInertia
public import CatLib.FusionCategory.Frobenius.MarkedInertia.DiskInertia

/-! # Curve inertia at a marked collision or a simultaneous pole
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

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

local notation "j₀" => RingHom.comp (pointOver T) (Constants.i (colorConstants w l))
local notation "z₀" => pointOver T ∘ Y.root
variable [IsAlgClosed K] [Fact p.Prime] [CharP l p] [CharP (AlgebraicClosure F) p] {M}
    {q : stabilizer w →* (colorChart w l).tameGroup p} {d : Form n}

theorem MarkedLevels.at_place
    (r : MarkedLevels (M.independent Y) hn (tameDeck M Y p) q)
    (curve : CurveField F) (nz : x (orderedDivisor w l) ≠ 0) (h : PlaceInertia U t)
    (a : (labelChart Y).B) (f : (labelChart Y).i a = T.map t)
    (v : Scaled (residueConstants j₀ U) (z₀) Z c) (z : Shape 𝕜 Z c d) :
    Covered (q '' twists (stabilizer w)) (labelTame Y p a) := by
  have := M.algebraic Y hn
  obtain ⟨_,g,e,u⟩ := place_agrees M T curve nz h hn p a f
  obtain ⟨b⟩ := (M.pure Y p).local_point (pointOver T)
  obtain ⟨i,o⟩ := priority Z
  rw [← u]
  exact r.cyclic z o (fixes_above b v o e h.small)

omit [IsAlgClosed K] [Fact p.Prime] [CharP l p] [CharP (AlgebraicClosure F) p] in
theorem place_image (p : ℕ)
    (curve : CurveField F) (nz : x (orderedDivisor w l) ≠ 0)
    (I : Subgroup (Gal(Ω/F))) (cl : IsCompact (I : Set (Gal(Ω/F))))
    (h : ∀ t ∈ I, PlaceInertia U t) :
    ∃ j : I →* (labelChart Y).B, (∀ t : I, (labelChart Y).i (j t) = T.map t.val) ∧
      IsCompact (((labelTame Y p).comp j).range : Set ((colorChart w l).tameGroup p)) := by
  let j : I →* (labelChart Y).B :=
    (T.map.comp I.subtype).codRestrict (labelChart Y).d.ker fun t =>
      place_degree T curve nz (h _ t.2)
  have u : Continuous j := (labelChart Y).inclusion.continuous.isClosedEmbedding
    (labelChart Y).inclusion.injective |>.isInducing.continuous_iff.mpr
      (T.cont.comp continuous_subtype_val)
  have := isCompact_iff_compactSpace.mp cl
  exact ⟨j,fun _ => rfl,isCompact_range ((label_continuous Y p).comp u)⟩

def PrimitiveOn (I : Subgroup (Gal(Ω/F))) (p : ℕ) (u : Ω) : Prop :=
  ∀ m : ℕ, 0 < m → ¬ p ∣ m → ∀ v : Ω, v^m = u →
    ∃ t ∈ I, IsPrimitiveRoot (t v / v) m


theorem compact_model (curve : CurveField F) (nz : x (orderedDivisor w l) ≠ 0)
    (I : Subgroup (Gal(Ω/F))) (cl : IsCompact (I : Set (Gal(Ω/F))))
    (h : ∀ t ∈ I, PlaceInertia U t) (v : Scaled (residueConstants j₀ U) (z₀) Z c)
    (pr : PrimitiveOn I p (form (z₀) d)) (o : Priority Z i) :
    ∃ H : Subgroup ((colorChart w l).tameGroup p),
      IsCompact (H : Set ((colorChart w l).tameGroup p)) ∧
      (H : Set ((colorChart w l).tameGroup p)) ⊆
        (colorChart w l).tameMap p '' (colorChart w l).loops ⊤ ∧
      (∀ w₀ ∈ H, ∃ g : Gal(K/(M.field Y hn)), Above (⊤ : IntermediateField 𝕜 K) i Z c g ∧
        tameDeck M Y p (ordered (M.independent Y) hn g (colorPerm w)) = w₀) ∧
      PrimitiveAt (M.independent Y) hn (tameDeck M Y p) i Z c d H := by
  obtain ⟨j,e,q⟩ := place_image T p curve nz I cl h
  obtain ⟨b⟩ := (M.pure Y p).local_point (pointOver T)
  refine ⟨_,q,?_,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact (place_agrees M T curve nz (h _ t.2) hn p _ (e t)).1
  · rintro _ ⟨t,rfl⟩
    obtain ⟨_,g,a,u⟩ := place_agrees M T curve nz (h _ t.2) hn p _ (e t)
    exact ⟨g,fixes_above b v o a (h _ t.2).small,u⟩
  intro m L y A ne
  have : CharP K p := charP_of_injective_algebraMap (algebraMap 𝕜 K).injective p
  have cop := mt (CharP.cast_eq_zero_iff K p m).mpr ne
  obtain ⟨t,ht,r⟩ := pr m A.pos cop _ (point_root b A d)
  obtain ⟨_,g,a,u⟩ := place_agrees M T curve nz (h _ ht) hn p _ (e ⟨t,ht⟩)
  exact ⟨g,fixes_above b v o a (h _ ht).small,primitive_point b A a (v.forms _) r,
    ⟨⟨t,ht⟩,u.symm⟩⟩

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
