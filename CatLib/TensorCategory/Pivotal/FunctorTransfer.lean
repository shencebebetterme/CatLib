/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:33:05 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TraceScaling
public import CatLib.TensorCategory.Pivotal.Cover.Preserving
public import CatLib.TensorCategory.Pivotal.TraceIdeal

/-! # Transferring trace hypotheses along pivotal functors

Etingof–Ostrik, Remark 2.9(2). A pivotal functor detects vanishing
of scalar traces. Its kernel lies in the negligible ideal, so Hom-finiteness
of the target suffices for Hom-finiteness of the quotient, even if the
original Hom spaces are infinite-dimensional.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
variable {k C D : Type*} [Field k] [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [Linear k C] [Linear k D] {F : C ⥤ D} [F.Additive] [F.Linear k]

/-- A linear functor whose kernel consists of negligible maps controls
the size of the quotient Hom spaces. -/
theorem CyclicTrace.hom_finite_of_kernel {V : Type*} [AddCommGroup V] [Module k V]
    (t : CyclicTrace k C V) (F : C ⥤ D) [F.Additive] [F.Linear k]
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), F.map f = 0 → f ∈ t.radical X Y)
    (X Y : t.Quot) [FiniteDimensional k (F.obj X.as ⟶ F.obj Y.as)] :
    FiniteDimensional k (X ⟶ Y) := by
  let u := F.mapLinearMap k (X := X.as) (Y := Y.as)
  let v := t.project.mapLinearMap k (X := X.as) (Y := Y.as)
  have sub : u.ker ≤ v.ker := fun f hf => (t.map_zero_iff f).mpr (h f hf)
  let : FiniteDimensional k ((X.as ⟶ Y.as) ⧸ u.ker) := u.quotKerEquivRange.symm.finiteDimensional
  apply FiniteDimensional.of_surjective (u.ker.liftQ v sub)
  intro f
  obtain ⟨g,e⟩ := t.project.map_surjective (X := X.as) (Y := Y.as) f
  exact ⟨Submodule.Quotient.mk g,e⟩

namespace FusionCenter.PivotalPair.Preserves
variable [MonoidalCategory C] [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]
    [F.Monoidal] {p : PivotalStructure C} {q : PivotalStructure D}
    (h : Preserves F p q)
    (u : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (v : Function.Injective (algebraMap k (End (𝟙_ D))))
include h u v

/-- Vanishing of the left trace can be checked in the target. -/
theorem leftTrace_zero_iff {X : C} (f : X ⟶ X) :
    p.leftTrace f = 0 ↔ q.leftTrace (F.map f) = 0 := by
  constructor
  · intro z
    rw [h.leftTrace, z, F.map_zero, zero_comp, comp_zero]
  intro z
  obtain ⟨a,e⟩ := u (End.of (p.leftTrace f))
  have eq : p.leftTrace f = a • 𝟙 _ := congrArg End.asHom e.symm
  rw [h.leftTrace, eq, F.map_smul, F.map_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, ε_η] at z
  have zero : a = 0 := v (by rw [map_zero]; exact End.ext z)
  rw [eq, zero, zero_smul]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D]

/-- The kernel of a pivotal functor with scalar units consists of negligible maps. -/
theorem negligible_of_map_zero {X Y : C} (f : X ⟶ Y) (hf : F.map f = 0) :
    f ∈ (p.cyclicTrace k).radical X Y := by
  intro g
  apply (h.leftTrace_zero_iff u v _).mpr
  rw [F.map_comp, hf, zero_comp]
  simp [PivotalStructure.leftTrace, pivotalEndTrace, leftQuantumTrace]

/-- It suffices for the target to have finite-dimensional Hom spaces. -/
theorem quotient_hom_finite (X Y : (p.cyclicTrace k).Quot)
    [FiniteDimensional k (F.obj X.as ⟶ F.obj Y.as)] :
    FiniteDimensional k (X ⟶ Y) :=
  (p.cyclicTrace k).hom_finite_of_kernel F (fun _ _ => h.negligible_of_map_zero u v) X Y

variable [MonoidalLinear k D]

/-- Condition (1) of Theorem 2.6 pulls back along pivotal functors. -/
theorem killsNilpotents (hq : (q.cyclicTrace k).KillsNilpotents) :
    (p.cyclicTrace k).KillsNilpotents := by
  intro X f hf
  apply (h.leftTrace_zero_iff u v f.asHom).mpr
  exact (q.cyclicTrace k).killsNilpotents_comap hq F f hf

end FusionCenter.PivotalPair.Preserves
end CatLib
