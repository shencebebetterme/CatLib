/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:46:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.PolynomialReaders

/-! # Stability of twisted cohomology detection

Each testing set admits its own local primitive. The group and
the testing sets can be infinite.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Module Filter
variable {Ω I J L : Type} {x : Ω → I → ℂ}
open Axes Growth.Torus groupCohomology
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [Axes V]
    {R : Ω → Representation ℂ G V} {S : Set G}

variable [FiniteDimensional ℂ V]

theorem Action.detection [Group.FG G] [Finite J] (h : Action x R) (A : J → Set G) (z) :
    ∀ᶠ w in around x z, Detection A (R w) ↔ Detection A (R z) := by
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  have := fin.to_subtype
  obtain ⟨e⟩ := evaluator h gen
  obtain ⟨κ⟩ := External.Companion.padic_iso 2
  let φ := atTime κ 0
  let L (w) := (e.fibre w κ).equations A φ
  let p (w) := Reader.value (J := J) (e.fibre w κ) φ
  let B (w) := principalMap (fun _ : Point κ => R w) φ
  have a (i) : Family x (fun w => L w i) := by
    refine Family.hom fun u v => ?_
    have r (g) := (e.family g).app v.fst
    rcases i with ⟨g,l⟩ | ⟨j,g⟩
    · exact (r (g*l)).sub (((h g).app (r l)).add (r g))
    exact (r g).sub (((h g).app (v.snd.get j)).sub (v.snd.get j))
  have b (g) : Family x (fun w => p w g) := Family.hom fun _ v => (e.family g).app v.fst
  have c (g) : Family x (fun w => B w g) := Family.hom fun _ v => ((h g).app v).sub v
  filter_upwards [extension (A := L) (p := p) (B := B) a b c z] with w u
  exact ((e.fibre w κ).detects A φ).trans (u.trans ((e.fibre z κ).detects A φ).symm)

open Growth.Association Sphere External External.Companion External.Companion.Weights

theorem Action.fan {r n : ℕ} {R : Ω → Representation ℂ (Ordered r n) V}
    (h : Action x R) (z) : ∀ᶠ w in around x z, FanDetection (R w) ↔ FanDetection (R z) := by
  have := ordered_fg r n
  simp only [fan_iff]
  exact h.detection (intervals r) z

end CatLib.Frobenius.Deformation
