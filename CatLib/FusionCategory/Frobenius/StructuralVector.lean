/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:17:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StructuralEntry

/-! # Linear combinations with structural coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory Filter FusionMultiplicity FusionMultiplicity.Rules
open Reynolds UltraLimit FusionTree
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I M J : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] (P : N.RigidForm k)
    (B : J → BraidedCategory P.Space)

variable {V W Y : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup Y] [Module k Y]

inductive Expansion : (Bases N k → V) → Prop where
  | fixed (v : V) : Expansion (fun _ => v)
  | add {f g} : Expansion f → Expansion g → Expansion (fun b => f b + g b)
  | smul {a f} : Structural P B a → Expansion f → Expansion (fun b => a b • f b)
  | congr {f g} : Expansion f → (∀ b, Normalized b → f b = g b) → Expansion g

namespace Expansion
variable {P B} {f : Bases N k → V} {g : Bases N k → W}

theorem apply (h : Expansion P B f) (L : V →ₗ[k] k) :
    Structural P B (fun b => L (f b)) := by
  induction h with
  | fixed v => exact .const _
  | add _ _ ih jh => exact (ih.add jh).congr fun _ _ => (map_add L _ _).symm
  | smul ha _ ih => exact (ha.mul ih).congr fun _ _ => (map_smul L _ _).symm
  | congr _ he ih => exact ih.congr fun b hb => congrArg L (he b hb)

theorem map (h : Expansion P B f) (L : V →ₗ[k] W) :
    Expansion P B (fun b => L (f b)) := by
  induction h with
  | fixed v => exact .fixed _
  | add _ _ ih jh => exact (ih.add jh).congr fun _ _ => (map_add L _ _).symm
  | smul ha _ ih => exact (smul ha ih).congr fun _ _ => (map_smul L _ _).symm
  | congr _ he ih => exact ih.congr fun b hb => congrArg L (he b hb)

theorem bilinear (h : Expansion P B f) (hg : Expansion P B g) (L : V →ₗ[k] W →ₗ[k] Y) :
    Expansion P B (fun b => L (f b) (g b)) := by
  induction h with
  | fixed v => exact hg.map (L v)
  | add _ _ ih jh =>
    exact (ih.add jh).congr fun _ _ => by rw [map_add,LinearMap.add_apply]
  | smul ha _ ih =>
    exact (smul ha ih).congr fun _ _ => by rw [map_smul,LinearMap.smul_apply]
  | congr _ he ih => exact ih.congr fun b hb => by rw [he b hb]

theorem sum {T : Type*} {f : T → Bases N k → V}
    (s : Finset T) (h : ∀ i ∈ s, Expansion P B (f i)) :
    Expansion P B (fun b => ∑ i ∈ s, f i b) := by
  induction s using Finset.induction_on with
  | empty => simpa using (fixed (P := P) (B := B) (0 : V))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Expansion
end CatLib.Frobenius.BraidCoordinates
