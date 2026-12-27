/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.InvariantForm
public import CatLib.HopfAlgebra.Quantum.LatticeDatum

/-!
# The weight lattice and its pairing with simple roots
-/

@[expose] public section

namespace CatLib.QuantumGroup

namespace Realization

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- The weight lattice `P` of a realization: the additive group of all linear forms `γ` on `h`
whose value `γ (coroot i)` on every simple coroot is an integer.

See more: berenstein-zelevinsky-quantum-cluster p.30 -/
def weightLattice (Rz : Realization C h) : AddSubgroup (Module.Dual ℂ h) where
  carrier := {γ | ∀ i, ∃ n : ℤ, γ (Rz.coroot i) = n}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    rintro a b ha hb i
    obtain ⟨m, hm⟩ := ha i
    obtain ⟨n, hn⟩ := hb i
    refine ⟨m + n, ?_⟩
    rw [LinearMap.add_apply, Int.cast_add, ← hm, ← hn]
  neg_mem' := by
    rintro a ha i
    obtain ⟨m, hm⟩ := ha i
    refine ⟨-m, ?_⟩
    rw [LinearMap.neg_apply, Int.cast_neg, ← hm]

/-- The integer value `γ (coroot i)` of a weight `γ` on the `i`-th simple coroot, as an additive
map from the weight lattice to the integers: the evaluation at `coroot i`, which on the weight
lattice takes values in the integers, followed by the inverse of the embedding of the integers
in the complex numbers. -/
noncomputable def corootValue (Rz : Realization C h) (i : I) : Rz.weightLattice →+ ℤ :=
  (AddMonoidHom.ofInjective (f := Int.castAddHom ℂ) Int.cast_injective).symm.toAddMonoidHom.comp
    (AddMonoidHom.codRestrict
      ((LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) (Rz.coroot i)).toAddMonoidHom.comp
        Rz.weightLattice.subtype)
      (Int.castAddHom ℂ).range
      (fun γ => by
        obtain ⟨n, hn⟩ := γ.2 i
        exact ⟨n, by simp [hn]⟩))

/-- The integer `corootValue i γ`, read as a complex number, is the value of the weight `γ` on
the `i`-th simple coroot. -/
theorem corootValue_cast (Rz : Realization C h) (i : I) (γ : Rz.weightLattice) :
    ((Rz.corootValue i γ : ℤ) : ℂ) = γ.1 (Rz.coroot i) :=
  congrArg Subtype.val ((AddMonoidHom.ofInjective (f := Int.castAddHom ℂ)
    Int.cast_injective).apply_symm_apply _)

variable {k : Type*} [Field k] (D : Datum k I)

/-- The distinguished elements of the weight lattice are the simple roots.
The factor `dᵢ` makes the integral pairing agree with each invariant form. -/
noncomputable def rootDatum (Rz : Realization D.toCartanDatum h) :
    LatticeDatum D Rz.weightLattice where
  root i := ⟨Rz.root i, fun j => ⟨D.A j i, Rz.root_coroot j i⟩⟩
  pairing i := (D.d i : ℤ) • Rz.corootValue i
  compatible i j := by
    have key : Rz.corootValue j ⟨Rz.root i, fun l => ⟨D.A l i, Rz.root_coroot l i⟩⟩
        = D.A j i := by
      apply Int.cast_injective (α := ℂ)
      rw [corootValue_cast, Rz.root_coroot j i]
    simp only [AddMonoidHom.smul_apply, smul_eq_mul, key]
    exact D.symm j i

@[simp] theorem coe_rootDatum_root (Rz : Realization D.toCartanDatum h) (i : I) :
    ((Rz.rootDatum D).root i : Module.Dual ℂ h) = Rz.root i := rfl

theorem rootDatum_pairing_cast (Rz : Realization D.toCartanDatum h) (B : Rz.InvariantForm)
    (i : I) (γ : Rz.weightLattice) :
    (((Rz.rootDatum D).pairing i γ : ℤ) : ℂ) = B.form (Rz.root i) γ.val := by
  rw [B.form_root, ← corootValue_cast]
  simp [rootDatum]

end Realization

end CatLib.QuantumGroup
