/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1605 and R1607.
-/
module

public import CatLib.TwoCategory.Condensation.Connected
public import CatLib.TwoCategory.Gray.Braided.PointParticles
public import CatLib.TwoCategory.MaximalAlgebra
public import CatLib.TwoCategory.Reconstruction
public import CatLib.FusionCategory.MaximalCondensation
public import CatLib.FusionCategory.Symmetric.FullCondensation

/-! # Condensing the loops of a fusion Gray monoid

Maximal condensation gives a simple object with completely anisotropic
local modules. In the braided case there is a condensation with a single
simple arrow from the tensor unit precisely when there are no emergent
fermions. Here the comparison is an equivalence of the actual hom category
with modules over the splitting monad, before any passage to the Morita dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Comparison.action AdmitsFusion.ofExisting

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [Bicategory B] [Strict B]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  {G : MonoidStructure B}

local notation "Ω" => EndMonoidal G.unit

/-- Every fusion Gray monoid admits a connected étale monad on the
tensor unit of largest dimension. Any separable splitting is simple,
and the local modules admit no further nontrivial condensation. -/
theorem IsFusion.exists_maximal_condensation (h : IsFusion k G) :
    letI := h.finite
    letI := endRigid G.unit
    letI := G.braided
    letI := h.braidedLoops
    ∃ (A : Ω) (m : MonObj A) (et : IsConnectedEtaleAlgebraObject k A)
        (s : SeparableSplitting m),
      Simple s.g ∧ SimpleObject s.target ∧
      (∀ (D : Ω) [MonObj D], IsConnectedEtaleAlgebraObject k D →
        fusionFPDim k D ≤ fusionFPDim k A) ∧
      (letI := et.1.1
       letI := LocalModules.braidedFusion k A et
       letI := (LocalModules.braidedFusion k A et).rigid
       IsCompletelyAnisotropic k (LocalModules A)) := by
  let := h.finite
  let := endRigid G.unit
  let := G.braided
  let := h.braidedLoops
  obtain ⟨A, m, et, bound⟩ := exists_isCondensable_maximal k (C := Ω)
  obtain ⟨s⟩ := (IsCondensationComplete.separable_iff_splits (FiniteSemisimple.complete (k := k)).2 A).mp et.1.2
  obtain ⟨g, simple⟩ := s.simple_of_connected k et.2
  refine ⟨A, m, et, s, g, simple, bound, (LocalModules.anisotropic_iff_maximal k A et).mpr ?_⟩
  intro D
  refine Quotient.inductionOn D ?_
  intro E le
  by_contra bad
  have lt := CondensableAlgebraClass.strictMono_fpDim (lt_of_le_not_ge le bad)
  exact lt.not_ge (bound E.obj.X E.property)

/-- Detect full-dimensional condensation from the arrow category of a splitting. -/
theorem IsFusion.full_iff_unique_arrow (h : IsFusion k G) :
    letI := h.finite
    letI := endRigid G.unit
    letI := G.braided
    letI := h.braidedLoops
    ∀ (A : Ω) (m : MonObj A), IsConnectedEtaleAlgebraObject k A →
      ∀ s : SeparableSplitting m, fusionFPDim k A = fusionGlobalFPDim (C := Ω) k ↔
        Subsingleton (SimpleClass (G.unit ⟶ s.target)) := by
  let := h.finite
  let := endRigid G.unit
  let := G.braided
  let := h.braidedLoops
  intro A m et s
  let := et.1.1
  let := RightModules.fusion k A et
  let E := SeparableSplitting.moduleEquivalence (A := Mon.mk A) k s
  let e := SimpleClass.equivOfEquivalence E.toFunctor.asEquivalence
  rw [et.full_iff_unique_simple k A]
  exact ⟨fun _ => e.injective.subsingleton, fun _ => e.symm.injective.subsingleton⟩

variable [CharZero k]

/-- A bosonic point-particle sector is characterized by a connected
étale monad whose splitting has just one simple incoming arrow class. -/
theorem BraidedFusion.no_fermions_iff_rank_one_condensation (C : BraidedFusion k G) :
    letI := G.braided
    ¬ C.HasEmergentFermions ↔ ∃ (A : Ω) (m : MonObj A) (_ : IsConnectedEtaleAlgebraObject k A)
      (s : SeparableSplitting m), SimpleObject s.target ∧
        Subsingleton (SimpleClass (G.unit ⟶ s.target)) := by
  let := C.fusion.finite
  let := endRigid G.unit
  let := C.fusion.braidedLoops
  let := C.braid.symmetricLoopsOfBraiding
  change ¬ (IsSuperTannakian k Ω ∧ ¬ IsTannakian k Ω) ↔ _
  rw [and_iff_right (isSuperTannakian_of_symmetric_over k Ω), not_not,
    isTannakian_iff_full_condensation k]
  constructor
  · rintro ⟨A, m, et, full⟩
    obtain ⟨s⟩ := (IsCondensationComplete.separable_iff_splits (FiniteSemisimple.complete (k := k)).2 A).mp et.1.2
    exact ⟨A, m, et, s, (s.simple_of_connected k et.2).2,
      (C.fusion.full_iff_unique_arrow A m et s).mp full⟩
  · rintro ⟨A, m, et, s, -, rank⟩
    exact ⟨A, m, et, (C.fusion.full_iff_unique_arrow A m et s).mpr rank⟩

end CatLib.TwoCategory.Gray
