/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:42:21 +08:00
-/
module

public import CatLib.FusionCategory.CondensationChains
public import CatLib.FusionCategory.EtaleLifting

/-! # Chains of extensions after an arbitrary condensation

For a connected étale algebra A, forgetting the base embedding sends
connected étale algebras of the local category onto the upper interval
above A. This need not be a bijection, but it preserves relative indices
and admits lifts of entire strict chains with a prescribed starting point.
The maximum possible remaining length is therefore exactly the Krull
dimension of the local algebra order. Neither transparency of A nor
nondegeneracy of the braiding is assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory CondensableAlgebraClass
open scoped CategoryTheory.Obj ENat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] (A : C) [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A)

/-- Forget the embedding of A from a local algebra viewed as an extension. -/
def ambientClasses :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    CondensableAlgebraClass k (LocalModules A) →o CondensableAlgebraClass k C := by
  let := ha.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  exact extensionClasses (etaleExtensionEquivalence k A ha.1.2)

/-- Local dimensions are rescaled by the dimension of the base. -/
theorem fpDim_ambientClasses :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    ∀ x, (ambientClasses k A ha x).fpDim = fusionFPDim k A * x.fpDim := by
  let := ha.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  intro x
  refine Quotient.inductionOn x ?_
  intro B
  exact fpDim_carrier k A ha B.obj.X

/-- Relative indices are unchanged by forgetting the base. -/
theorem fpIndex_ambientClasses :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    ∀ x y, (ambientClasses k A ha x).fpIndex (ambientClasses k A ha y) = x.fpIndex y := by
  let := ha.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  exact fpIndex_of_scale (ambientClasses k A ha) (fpDim_ambientClasses k A ha)

/-- Distinct comparable classes remain distinct in the ambient category. -/
theorem strictMono_ambientClasses :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    StrictMono (ambientClasses k A ha) := by
  let := ha.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  exact strictMono_of_fpIndex (ambientClasses k A ha) (fpIndex_ambientClasses k A ha)

/-- The local tensor unit represents the initial extension of A. -/
@[simp] theorem ambientClasses_bot :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    ambientClasses k A ha ⊥ = of ha := by
  let := ha.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  have h : of ha ≤ ambientClasses k A ha ⊥ :=
    base_le_extensionClasses (etaleExtensionEquivalence k A ha.1.2) ha _
  apply Eq.symm
  apply (fpIndex_eq_one_iff h).mp
  rw [fpIndex, fpDim_ambientClasses, fpDim_bot, mul_one, fpDim_of,
    div_self (fusionFPDim_pos_of_nonzero k A ha.not_isZero).ne']

/-- Every extension of a given local algebra lifts relative to the original
embedding of the base. -/
theorem ambientClasses_image_Ici :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    ∀ x, ambientClasses k A ha '' Set.Ici x = Set.Ici (ambientClasses k A ha x) := by
  let := ha.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  exact extensionClasses_image_Ici (etaleExtensionEquivalence k A ha.1.2)

/-- The range is the full upper interval above the chosen algebra. -/
theorem ambientClasses_range :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    Set.range (ambientClasses k A ha) = Set.Ici (of ha) := by
  let := ha.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  have e := ambientClasses_image_Ici k A ha ⊥
  rwa [Set.Ici_bot, Set.image_univ, ambientClasses_bot] at e

/-- Lift an entire strict chain starting at a specified relative algebra. -/
theorem lift_ambient_series :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    ∀ x (p : LTSeries (CondensableAlgebraClass k C)), p.head = ambientClasses k A ha x →
      ∃ q : LTSeries (CondensableAlgebraClass k (LocalModules A)), q.head = x ∧
        q.map (ambientClasses k A ha) (strictMono_ambientClasses k A ha) = p :=
  (strictMono_ambientClasses k A ha).lift_series_of_image_Ici (ambientClasses_image_Ici k A ha)

/-- The maximum remaining length is independent of the base embedding. -/
theorem coheight_ambientClasses :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    ∀ x, Order.coheight (ambientClasses k A ha x) = Order.coheight x :=
  (strictMono_ambientClasses k A ha).coheight_of_image_Ici (ambientClasses_image_Ici k A ha)

/-- After condensing A one can make exactly as many further strict
condensations as measured by the coheight of A in the ambient order. -/
theorem krullDim_condensableClasses :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    Order.krullDim (CondensableAlgebraClass k (LocalModules A)) =
      (Order.coheight (of ha) : WithBot ℕ∞) := by
  let := ha.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  rw [← Order.coheight_bot_eq_krullDim, ← coheight_ambientClasses k A ha, ambientClasses_bot]

/-- Forgetting the relative algebra of a specified embedding recovers its
codomain up to algebra isomorphism. -/
theorem ambientClasses_fromExtension {B : C} [MonObj B]
    (hb : IsConnectedEtaleAlgebraObject k B) (u : A ⟶ B) [IsMonHom u] :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    letI := hb.1.1
    ambientClasses k A ha (of (fromExtension_connectedEtale k A u hb)) = of hb := by
  let := ha.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let := hb.1.1
  let d : Under (CommMon.mk A) := Under.mk
    (show CommMon.mk A ⟶ CommMon.mk B from CommMon.homMk (Mon.ofHom u))
  let i := (Under.forget (CommMon.mk A) ⋙ CommMon.forget₂Mon C).mapIso (fromExtensionIso d)
  exact Quotient.sound ⟨ObjectProperty.isoMk _ i⟩

/-- All relative realizations of a fixed codomain have the same coheight,
independently of the embedding chosen in the first stage. -/
theorem coheight_fromExtension {B : C} [MonObj B]
    (hb : IsConnectedEtaleAlgebraObject k B) (u : A ⟶ B) [IsMonHom u] :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    letI := hb.1.1
    Order.coheight (of (fromExtension_connectedEtale k A u hb)) = Order.coheight (of hb) := by
  let := ha.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let := hb.1.1
  rw [← coheight_ambientClasses k A ha, ambientClasses_fromExtension]

/-- An ordered list of strict indices can be realized from A to a
maximal algebra precisely when it can be realized from the tensor unit
to a maximal algebra after condensation of A. -/
theorem terminalSeries_iff (indices : List ℝ) :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    Nonempty (terminalSeries (of ha) indices) ↔
      Nonempty (terminalSeries (⊥ : CondensableAlgebraClass k (LocalModules A)) indices) := by
  let := ha.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  rw [← ambientClasses_bot k A ha]
  exact terminalSeries_nonempty_iff (ambientClasses k A ha)
    (strictMono_ambientClasses k A ha) (fpIndex_ambientClasses k A ha)
    (ambientClasses_image_Ici k A ha) ⊥ indices

end CatLib.LocalModules
