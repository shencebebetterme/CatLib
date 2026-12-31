/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:54:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PencilEvaluations
public import CatLib.FusionCategory.Frobenius.RefinedField
public import CatLib.FusionCategory.Frobenius.RootDivisors

/-! # Horizontal inertia at the axes of a root chart -/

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
open ColoredBraid Sphere
variable {m : ℕ} {B G : Type} [CommRing B] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {O S' : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {J : Subgroup (RingAut S')}
    {P : Realized m e v ρ O S'} (A : Labels P H J)
variable {ι : Type*} {D : Type} [Group D] {w : Fin n → ι} [IsDomain R]
    {p : ℕ} {lab : Labels P (colorPerm w) J} {pos : 0 < m}
    {f : stabilizer w →* D}

namespace Refinement

variable (M : Refinement p lab pos f)

open Filter Mixed Mixed.Loops
open scoped unitInterval
variable {M} {hn : 0 < n} {b : Fin (n+1) → Form n}

variable {N : Type} [Field N] [Algebra ℂ N]

namespace FieldData
variable (F : FieldData M N) (s : Spanning b)
include s

theorem ratio_group :
    Over F.orderedAction (IntermediateField.adjoin ℂ (range (ratios b F.z))) := by
  rw [s.field F.independent (Nat.cast_ne_zero.mpr F.positive.ne')]
  exact F.galois

theorem ratio_independent : AlgebraicIndependent ℂ (ratios b F.z) := by
  have := F.galois.algebraic
  exact s.independent F.independent (Nat.cast_ne_zero.mpr F.positive.ne')

variable {F}
theorem axis (F : FieldData M N) (h : M.Controlled hn) {y : Fin n → N}
    (root : y ^ m = ratios b F.z) (i : Fin n) :
    ∃ W, Divisor y (X i : MvPolynomial (Fin n) ℂ) W ∧
      Distinct (F.orderedAction.comp (keeps F.orderedAction y).subtype) W := by
  have := F.galois.algebraic
  obtain ⟨U,u⟩ := F.coord.directions F.positive M.ordered_cover.surjective s
  obtain ⟨γ,t,closed⟩ := h.samples s i u
  obtain ⟨W,d,f⟩ := t.valuation (F.coord.ratios_eval F.positive M.ordered_cover.surjective b)
    F.coord.fractions F.coord.injective (F.ratio_group s)
    (M.stable.action.comp M.ordered.subtype) (fun g => F.equiv g.val)
    (F.ratio_independent s) (y := y i) (congrFun root i)
    (keeps F.orderedAction y) (fun g => g.2 i)
    (Eventually.of_forall fun a => Eventually.of_forall (closed a))
  rw [← root] at d
  exact ⟨_,d.roots pos,f⟩

end FieldData

end Refinement

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
