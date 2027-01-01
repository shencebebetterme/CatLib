/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:13:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.CurvePoint

/-! # Lifting primitivity of a character on the curve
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

variable {m : ℕ} {L : IntermediateField (AlgebraicClosure l) K} {y : Form n → Kˣ}
    (A : Layer m (units (M.independent Y) hn) y L (flags (M.independent Y) hn))
    {g : Gal(K/(M.field Y hn))} {d : Form n}

include A in
theorem root_regular (g : Gal(K/(M.field Y hn))) (d : Form n) :
    g (y d).val ∈ r.A := by
  apply r.closed
  refine IsIntegral.of_pow A.pos ?_
  rw [← map_pow,← Units.val_pow_eq_pow_val,A.root]
  have f : g (α d).val = (α d).val :=
    fixes (IntermediateField.subset_adjoin _ _ (mem_range_self (f := values α) d)) g
  rw [f]
  exact integral_mem (point_form (Y := Y) (hn := hn) r d).1

include A in
theorem point_root (d : Form n) :
    (pointEval r).val (y d).val ^ m = form (ζ) d := by
  have h : (y d).val ∈ (pointEval r).dom := root_regular r A 1 d
  rw [← (pointEval r).pow h,← Units.val_pow_eq_pow_val,A.root]
  exact (point_form (Y := Y) (hn := hn) r _).2

include r in
theorem primitive_point [ExpChar E p] {t : E ≃+* E} (e : Agrees M Y hn u g t)
    (ne : form (ζ) d ≠ 0)
    (prim : IsPrimitiveRoot (t ((pointEval r).val (y d).val) / (pointEval r).val (y d).val) m) :
    IsPrimitiveRoot (A.phase d g) m := by
  let f := pointEval r
  let b := (y d).val
  have nz : f.val b ≠ 0 := fun z => ne ((point_root r A d).symm.trans
    (by rw [show (pointEval r).val (y d).val = 0 from z,zero_pow A.pos.ne']))
  have m₀ : b ∈ f.dom := root_regular r A 1 d
  have m₁ : g b ∈ f.dom := root_regular r A g d
  have q : f.val (g b) = t (f.val b) := by
    rw [f.on_mem m₀,f.on_mem m₁]
    exact r.equivariant g.toRingEquiv t e ⟨_,m₀⟩ ⟨_,m₁⟩ rfl
  refine ⟨A.phase_pow _ _,fun a ha => prim.dvd_of_pow_eq_one a ?_⟩
  change (g b / b) ^ a = 1 at ha
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero a (y d).ne_zero)] at ha
  change (t (f.val b) / f.val b) ^ a = 1
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero a nz),← q,← f.pow m₁,← f.pow m₀,ha]

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
