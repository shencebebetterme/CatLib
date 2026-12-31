/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:56:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ConfigurationProbes

/-! # Absence of point inertia after adjoining roots on every configuration chart -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
open ColoredCoordinates ColoredBraid Arrangement Arrangement.Diagonal MvPolynomial

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] {P : NormalExtension (Base w l)} {A : Constants P l}

local notation "𝕜" => AlgebraicClosure l

open Detectors Detectors.Frame

variable {M : Detectors.Frame A K} {Y : RootFrame P}

open IntermediateField

variable {hn : (n:AlgebraicClosure l) ≠ 0} {Q : Type} [Group Q] {π : A.degree.ker →* Q}
    {T : Set P.S} {m : ℕ} {y : Form n → Kˣ}

variable {L : IntermediateField (AlgebraicClosure l) K}

open Filter

variable {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra (AlgebraicClosure l) E]
    {V : ValuationSubring E} {t : E} {G : Filter (PartialMap K E)} {x : Fin n → AlgebraicClosure l}
    {i : Choice (Form n)} {w₀ : Flag (AlgebraicClosure l)
      (values (units (M.independent Y) hn)) i n}

variable {p : ℕ} [Fact p.Prime] [CharP l p] [CharP F p] [Algebra.IsAlgebraic F E]

variable [IsAlgClosed E] [IsAlgClosed K]
    [Algebra (M.field Y hn) L] [IsScalarTower (M.field Y hn) L K]
    [FiniteDimensional (M.field Y hn) L] [IsGalois (M.field Y hn) L]

include p in
theorem chart_free (d : M.Presentation Y hn π m T y L) (line : Line 𝕜 F V t)
    (w₀ : Flag 𝕜 (values (units (M.independent Y) hn)) i n) :
    NoInertia (fieldOf 𝕜 (w₀.coord y)) L (ring 𝕜 (weight (units (M.independent Y) hn)) i) := by
  have one : ∃ b, units (M.independent Y) hn b = 1 := ⟨none,Units.ext rfl⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap 𝕜 _).injective p
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F _).injective p
  have cop : p.Coprime m := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun h => d.primeTo ((CharP.cast_eq_zero_iff K p _).mpr h))
  have := M.algebraic Y hn
  obtain ⟨b,c⟩ := w₀.root_parameters one (M.independent Y) d.root
  let Z := fieldOf 𝕜 (w₀.coord y)
  have sub : Z ≤ L := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    rw [values,Flag.coord,Units.val_div_eq_div_val]
    exact L.div_mem (d.mem _) (d.mem _)
  have := w₀.algebraic one d.root
  have low : M.field Y hn ≤ Z := w₀.field one d.root
  let _ := (IntermediateField.inclusion sub).toRingHom.toAlgebra
  have : IsScalarTower Z L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨fin,gal⟩ := galois_above low sub
  have h := (admissible (p := p) d line w₀).probes line c d.pos cop
  exact (h.noInertia c).congr (w₀.norm_eq_root d.pos d.root).symm

include p in
theorem configuration_layer (d : M.Presentation Y hn π m T y L) (line : Line 𝕜 F V t) :
    Layer m (units (M.independent Y) hn) y L (flags (M.independent Y) hn) :=
  d.layer fun i => chart_free (p := p) d line (flags (M.independent Y) hn i)

end Axis

end CatLib.Frobenius.External.Companion.Specialization
