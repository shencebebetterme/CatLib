/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:28:51 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.StructuralIso
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-! # Detection of structural permutations by cartesian products

Evaluate in types with a distinct input value for every occurrence of a
variable. This single evaluation detects universal equality of paths.
-/

@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I : Type*} {X : Type}

namespace Boundary

/-- A tuple of values, one for each occurrence. -/
def fill : (a : Boundary I) → (a.Port → X) → a.obj (fun _ => X)
  | .empty, _ => PUnit.unit
  | .wire _, f => f ()
  | .pair a b, f => (a.fill (f ∘ Sum.inl), b.fill (f ∘ Sum.inr))

/-- Project to one occurrence. -/
def read : (a : Boundary I) → a.obj (fun _ => X) → a.Port → X
  | .empty, _ => Empty.elim
  | .wire _, x => fun _ => x
  | .pair a b, x => Sum.elim (a.read x.1) (b.read x.2)

@[simp] theorem read_fill (a : Boundary I) (f : a.Port → X) (i : a.Port) :
    a.read (a.fill f) i = f i := by
  induction a with
  | empty => exact Empty.elim i
  | wire => rfl
  | pair a b ih jh =>
    change a.Port ⊕ b.Port at i
    cases i with
    | inl i => exact ih (f ∘ Sum.inl) i
    | inr i => exact jh (f ∘ Sum.inr) i

end Boundary

namespace StructuralPath
variable {a b : Boundary I}

/-- Structural cartesian isomorphisms act on tuples by the recorded permutation. -/
theorem read_iso (p : StructuralPath I a b) (x : a.obj (fun _ => X)) (i : b.Port) :
    b.read ((p.iso (fun _ => X)).hom x) i = a.read x (p.route i) := by
  induction p with
  | refl | left => rfl
  | assoc a b c =>
    change a.Port ⊕ b.Port ⊕ c.Port at i
    rcases i with _ | (_ | _) <;> rfl
  | swap a b =>
    change b.Port ⊕ a.Port at i
    cases i <;> rfl
  | symm p ih =>
    have h := ih ((p.iso (fun _ => X)).inv x) (p.route.symm i)
    rw [Iso.inv_hom_id_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  | trans p q ih jh => exact (jh _ i).trans (ih _ _)
  | @pair a b c d p q ih jh =>
    change b.Port ⊕ d.Port at i
    cases i with
    | inl i => exact ih x.1 i
    | inr i => exact jh x.2 i

/-- A single tuple with distinguishable entries detects the whole permutation. -/
theorem tuple_eq_iff (p q : StructuralPath I a b) :
    (p.iso (fun _ => a.Port)).hom (a.fill id) = (q.iso (fun _ => a.Port)).hom (a.fill id) ↔
    p.route = q.route := by
  refine ⟨fun h => Equiv.ext fun i => ?_, fun h => by rw [coherence_of_route _ p q h]⟩
  simpa only [read_iso, read_fill, id] using congrArg (fun t => b.read (X := a.Port) t i) h

/-- Testing on cartesian products of types suffices, even for repeated letters. -/
theorem types_iff (p q : StructuralPath I a b) :
    p.naturalIso (Type 0) = q.naturalIso (Type 0) ↔ p.route = q.route := by
  refine ⟨fun h => (tuple_eq_iff p q).mp ?_, naturalIso_eq_of_route _ p q⟩
  exact congrArg (fun e : a.functor (Type 0) ≅ b.functor (Type 0) =>
    e.hom.app (fun _ => a.Port) (a.fill id)) h

/-- An equality of structural natural isomorphisms valid in types holds
in every symmetric monoidal category. -/
theorem naturalIso_eq_of_types (C : Type*) [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    (p q : StructuralPath I a b) (h : p.naturalIso (Type 0) = q.naturalIso (Type 0)) :
    p.naturalIso C = q.naturalIso C :=
  naturalIso_eq_of_route _ p q ((types_iff p q).mp h)

end StructuralPath
end CatLib.StringDiagram
