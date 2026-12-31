/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:03:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BasedRotations

/-! # Colored Artin quotients with the prescribed disk relations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open scoped unitInterval
variable {H : Subgroup (Equiv.Perm (Fin n))} {Q : Type} [Group Q]
    {m : ℕ} {V : ValuationSubring ℂ}

open Shrinking Filter
open ArtinBraid hiding block
open BraidPadding Sphere Motion ColoredBraid MulOpposite
open Path.Homotopic.Quotient renaming mk → pathClass

variable {ι : Type*} (w : Fin n → ι)

def coloredLoop (p : Path (origin n).val (origin n).val) : (configurationGroup w)ᵐᵒᵖ :=
  op (FundamentalGroup.fromPath (pathClass (p.map (Intermediate.continuous_mark (colorPerm w)))))

theorem coloredLoop_braid (p : Path (origin n).val (origin n).val) :
    (configurationBraids w (coloredLoop w p)).val = braid p := by
  apply (artinLoops n).injective
  rw [forget_configuration,braid_origin]
  apply unop_injective
  change FundamentalGroup.mapOfEq _ (Intermediate.erase_point (colorPerm w)) _ = _
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

variable {w} (hn : 0 < n) {T : Reading (Colored (colorPerm w)) Q}

def braidImage (hn : 0 < n) (T : Reading (Colored (colorPerm w)) Q) : stabilizer w →* Q :=
  (read (T.pull (slice (colorPerm w) hn)) (basePoint w)).comp (configurationBraids w).symm.toMonoidHom

include hn in
theorem twist_orders (T : Reading (Colored (colorPerm w)) Q)
    (good : Good V (origin n).val)
    (kill : ∀ {b : Space n} (γ : Path b b) {Z}, Shrinks V Z γ →
      walk T (γ.map (forget _).continuous) ^ m = 1) :
    ∀ b ∈ twists (stabilizer w), braidImage hn T b ^ m = 1 := by
  let U := T.pull (slice (colorPerm w) hn)
  unfold braidImage
  intro b hb
  by_cases e : b.val = 1
  · rw [show b = 1 from Subtype.ext e,map_one,one_pow]
  obtain ⟨a,A,ha,p,ga,hp⟩ := based_turn hb e good
  have eq := (configurationBraids w).symm_apply_eq.mpr
    (Subtype.ext ((coloredLoop_braid w _).trans hp).symm)
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,eq]
  change walk U (((p.trans (turn ha)).trans p.symm).map
    (Intermediate.continuous_mark (colorPerm w))) ^ m = 1
  have rot : walk U ((turn ha).map (Intermediate.continuous_mark (colorPerm w))) ^ m = 1 :=
    kill (normalizedTurn hn ha) (spin_shrinks hn ha ga)
  rw [Path.map_trans,Path.map_trans,walk_trans,walk_trans,← Path.map_symm,
    walk_symm,conj_pow,rot,mul_one,mul_inv_cancel]

include hn in
theorem Bounds.image (B : Bounds V (colorPerm w) m T)
    (good : Good V (origin n).val) :
    Surjective (braidImage hn T) ∧ ∀ b ∈ twists (stabilizer w), braidImage hn T b ^ m = 1 :=
  ⟨(B.surjective hn good).comp (configurationBraids w).symm.surjective,
    twist_orders hn T good B.twist⟩

include hn in
theorem Bounds.braid (B : Bounds V (colorPerm w) m T)
    (good : Good V (origin n).val) :
    ∃ π : stabilizer w →* Q, Surjective π ∧ ∀ b ∈ twists (stabilizer w), π b ^ m = 1 :=
  ⟨_,B.image hn good⟩

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
