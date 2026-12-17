/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:15:08 +08:00
-/
module

public import CatLib.RepresentationTheory.RectangularSpecht
public import Mathlib.RepresentationTheory.Character
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Self-duality for symmetric group representations

Every permutation is conjugate to its inverse. Thus the character formula
for intertwining spaces shows that an irreducible symmetric group module
admits a nonzero map to its dual. No splitting-field hypothesis is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.RectangularTableau
open Equiv Representation
open scoped MonoidAlgebra
variable {k : Type*} [Field k] {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem dual_character (ρ : Representation k (Perm ι) V) :
    ρ.dual.character = ρ.character := by
  funext g
  obtain ⟨h,hh⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr g.cycleType_inv)
  rw [char_dual, ← char_conj ρ g⁻¹ h, hh]

/-- Any irreducible representation of a symmetric group in characteristic
zero is self-dual. -/
theorem self_dual [CharZero k] (ρ : Representation k (Perm ι) V) [IsIrreducible ρ] :
    Nonempty (ρ.Equiv ρ.dual) := by
  let : Invertible (Nat.card (Perm ι) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have eq : Module.finrank k (ρ.IntertwiningMap ρ.dual) =
      Module.finrank k (ρ.IntertwiningMap ρ) := by
    apply Nat.cast_injective (R := k)
    rw [← card_inv_mul_sum_char_mul_char_eq_finrank,
      ← card_inv_mul_sum_char_mul_char_eq_finrank, dual_character]
  have nz : Nontrivial V := ρ.asModuleEquiv.nontrivial_congr.mp
    (IsSimpleModule.nontrivial k[Perm ι] ρ.asModule)
  have : Nontrivial (ρ.IntertwiningMap ρ) := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact ⟨⟨IntertwiningMap.id ρ, 0, fun h => hv (congrArg (fun f => f v) h)⟩⟩
  have : Nontrivial (ρ.IntertwiningMap ρ.dual) := Module.finrank_pos_iff.mp (eq.symm ▸
    (Module.finrank_pos_iff.mpr this))
  obtain ⟨f,hf⟩ := exists_ne (0 : ρ.IntertwiningMap ρ.dual)
  have inj := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) Subspace.dual_finrank_eq.symm).mp inj
  exact ⟨f.ofBijective ⟨inj,surj⟩⟩

variable (k) (m n : ℕ)
local notation "G" => Perm (Box m n)

/-- The representation of the permutation group on the boxes by left
multiplication in the Specht left ideal. -/
def rep : Representation k (G) (specht k m n) :=
  Representation.ofModule' (specht k m n)

theorem rep_apply (g : G) (v : specht k m n) :
    rep k m n g v = MonoidAlgebra.of k _ g • v := rfl

theorem rep_algebra (a : k[G]) (v : specht k m n) :
    (rep k m n).asAlgebraHom a v = a • v := by
  unfold rep Representation.asAlgebraHom Representation.ofModule'
  rw [_root_.Equiv.apply_symm_apply]
  rfl

instance rep_irreducible [CharZero k] : IsIrreducible (rep k m n) := by
  rw [irreducible_iff_isSimpleModule_asModule]
  let e : (rep k m n).asModule ≃ₗ[k[G]] specht k m n :=
    { (rep k m n).asModuleEquiv.toAddEquiv with
      map_smul' := fun r x => (asModuleEquiv_map_smul _ r x).trans (rep_algebra k m n _ _) }
  exact IsSimpleModule.congr e

end CatLib.RectangularTableau
