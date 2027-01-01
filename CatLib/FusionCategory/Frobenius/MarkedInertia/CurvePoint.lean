/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:12:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.PlacedEvaluation

/-! # An inertia element of a valued curve fixes the normalized point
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

open Detectors Axis IsLocalRing
variable {M Y} {p : ℕ} {E : Type} [Field E] {U : ValuationSubring E}
    {u : (colorExtension w l).S →+* E} (r : LocalPoint M.j u p)
    {hn : (n:AlgebraicClosure l) ≠ 0} {i : Choice (Form n)}
    {Z : Set (Form n)} {c : Form n → AlgebraicClosure l}

local notation "ρ" => u.comp (Constants.i (colorConstants w l))
local notation "ζ" => u ∘ Y.root
local notation "α" => units (M.independent Y) hn

local notation "Δ" => charts (weight α) (⊤ : IntermediateField 𝕜 K) i

variable (D : Scaled (residueConstants (u.comp (colorConstants w l).i) U) (u ∘ Y.root) Z c) (o : Priority Z i)

def atPlace : Δ →+* U :=
  let f := pointEval r
  let h : Δ ≤ f.dom := fun _ m => (PartialMap.mem_regular.mp (on_chart r D o m)).1
  (f.restrict h).codRestrict U.toSubring fun x => by
    rw [PartialMap.restrict_apply]
    exact (PartialMap.mem_regular.mp (on_chart r D o x.2)).2

theorem place_value (x : Δ) : (atPlace (hn := hn) r D o x).val = (pointEval r).val x.val :=
  PartialMap.restrict_apply _ _ _

theorem place_center : Center α (⊤ : IntermediateField 𝕜 K) i Z c (residueConstants ρ U)
    ((residue U).comp (atPlace r D o)) := by
  refine ⟨D.nonzero,fun b z eq => ?_,fun s b m z eq => ?_⟩
  · apply (reads_constant ρ U b).value
    rw [place_value,eq,(point_scalar _ _).2]
  apply (D.ratio _ _ (o _ _ m)).value
  rw [place_value,eq,(point_ratio _ _ _ (D.forms b)).2]

variable [ExpChar E p] {t : E ≃+* E} {g : Gal(K/(M.field Y hn))}

def Agrees (M : Detectors.Frame (colorConstants w l) K) (Y : RootFrame (colorExtension w l))
    (hn : (n:𝕜) ≠ 0) (u : (colorExtension w l).S →+* E)
    (g : Gal(K/(M.field Y hn))) (t : E ≃+* E) : Prop :=
  ∀ s, ∃ s', M.j s' = g (M.j s) ∧ u s' = t (u s)

include r D o in
theorem fixes_above (e : Agrees M Y hn u g t) (small : ∀ x ∈ U, U.valuation (t x - x) < 1) :
    Above (⊤ : IntermediateField 𝕜 K) i Z c g := by
  refine (place_center (hn := hn) r D o).above (norm_base (fun _ _ => trivial)) ?_
  intro x y h
  let l : Δ ≤ r.A := fun _ m => (PartialMap.mem_regular.mp (on_chart r D o m)).1
  have eq : (atPlace (hn := hn) r D o y).val = t (atPlace (hn := hn) r D o x).val :=
    r.equivariant g.toRingEquiv t e (Subring.inclusion l x) (Subring.inclusion l y) h.symm
  symm
  rw [RingHom.comp_apply,RingHom.comp_apply,← sub_eq_zero,← map_sub,
    residue_eq_zero_iff,U.valuation_lt_one_iff]
  change U.valuation ((atPlace (hn := hn) r D o y).val - _) < 1
  rw [eq]
  exact small _ (atPlace _ _ _ x).2

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
