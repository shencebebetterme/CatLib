/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:26:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WittRoots
public import CatLib.FusionCategory.Frobenius.DiagonalRelations

/-! # Coordinates of the lifted diagonal arrangement -/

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

open CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {p m : ℕ} [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]

def coords (p : ℕ) [Fact p.Prime] (x : Fin n → K) : Fin n → W p K := fun i => teichmuller p (x i)

omit [CharP K p] [PerfectRing K p] in
theorem coords_eq : WittVector.constantCoeff ∘ coords p x = x :=
  funext fun i => teichmuller_coeff_zero p (x i)

omit [CharP K p] [PerfectRing K p] in
theorem coord_action {G : Type} [Group G] (φ : G →* RingAut K) (g : G) (i : Fin n) :
    lift p φ g (coords p x i) = coords p (φ g ∘ x) i :=
  map_teichmuller p (φ g).toRingHom _

variable (p) (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0)

omit [CharP k p] [PerfectRing k p] [PerfectRing K p] in
include h hn in
theorem unit_form (b : Form n) : IsUnit (form (coords p x) b) := by
  apply isUnit_of_coeff_zero_ne_zero
  change WittVector.constantCoeff (form (coords p x) b) ≠ 0
  rw [form_map,coords_eq]
  exact detect h hn b

def forms (b : Form n) : (W p K)ˣ := (unit_form p h hn b).unit

omit [CharP k p] [PerfectRing k p] [PerfectRing K p] in
theorem val_forms (b) : (forms p h hn b).val = form (coords p x) b := rfl

omit [CharP k p] [PerfectRing k p] [PerfectRing K p] in
theorem reduce_forms : reduce WittVector.constantCoeff (forms p h hn) = units h hn := by
  funext b
  apply Units.ext
  change WittVector.constantCoeff (form (coords p x) b) = form x b
  rw [form_map,coords_eq]

omit [CharP k p] [PerfectRing k p] [PerfectRing K p] in
theorem fixed_forms (b) : (forms p h hn b).val ∈
    invariants (lift p (action (fieldOf k (units h hn)))) := by
  have z (i) : x i ∈ fieldOf k (units h hn) :=
    (field_eq h hn).symm ▸ IntermediateField.subset_adjoin _ _ (mem_range_self i)
  let φ := action (fieldOf k (units h hn))
  intro g
  have e : (lift p φ g).toRingHom ∘ coords p x = coords p x := funext fun i => by
    change lift p φ g (coords p x i) = _
    rw [coord_action,show φ g ∘ x = x from funext (fun j => fixes (z j) g)]
  rw [val_forms]
  exact (form_map (lift p φ g).toRingHom _ b).trans (congrArg (fun v => form v b) e)

omit [CharP k p] [PerfectRing k p] in
theorem data (pos : 0 < m) (tame : (m:K) ≠ 0)
    {y : Form n → Kˣ} (root : ∀ d, y d ^ m = units h hn d) :
    ∃ Y, LiftData k m (units h hn) y (forms p h hn) Y := by
  obtain ⟨Y,r,z⟩ := root_family pos tame (reduce_forms p h hn) root
  exact ⟨Y,tame,reduce_forms p h hn,z,compatible (coords p x) h hn _ _ (val_forms p h hn),
    r,fixed_forms p h hn⟩

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
