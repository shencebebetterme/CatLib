/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:46:03 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction
public import CatLib.HopfAlgebra.Quantum.HighestWeight.TypeOneCategory
public import CatLib.HopfAlgebra.Quantum.WeightBasis

/-! # Recovering a grading from an ordinary type-one restriction

At a parameter of infinite order, the torus eigenvalues of each divided
power applied to a weight vector determine all coordinates of its new
degree. Thus a torus eigenbasis already satisfies the integral shift law.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Module ModuleRep
universe u

/-- A simultaneous eigenbasis with integral labels has the divided-power shift law. -/
def WeightBasis.ofToral {k I α : Type*} [Field k] {D : Datum k I}
    (hq : ¬ IsOfFinOrder D.q) {X : FiniteModuleRep k (Specialized D)}
    (b : Basis α k X.V) (d : α → I → ℤ) (hb : ∀ j, HasWeight D X (d j) (b j)) :
    WeightBasis D X α where
  basis := b
  degree := d
  toral := hb
  shift s i n a j h := by
    let ρ := X.ρ.comp (fromOrdinary D)
    let e := Action.of (rootAction D ρ)
    have mem {x : X.V} {w : I → ℤ} (hx : HasWeight D X w x) :
        e x ∈ weightSpace D.rootLattice (Action (rootAction D ρ)) (D.weight w) := by
      apply (mem_rootWeightSpace_iff D ρ x w).mpr
      intro t
      simp only [ρ, AlgHom.comp_apply, K, fromOrdinary_gen]
      exact hx t
    by_contra hne
    apply h
    have hz := repr_eq_zero_of_mem_weightSpace (D.generic_powers hq) (b.map e)
      (fun j => D.weight (d j)) (fun j => by simpa only [Basis.map_apply] using mem (hb j))
      (mem (hasWeight_dp D (hb a) s i n)) (D.weight_injective.ne hne)
    simpa only [Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using hz

/-- A specialized representation whose ordinary restriction is type one admits
an integral weight basis at any parameter of infinite order. -/
theorem exists_weightBasis_of_generic {k I : Type u} [Field k] {D : Datum k I}
    (hq : ¬ IsOfFinOrder D.q) (X : FiniteModuleRep k (Specialized D))
    (hX : ordinaryTypeOne D ((FiniteModuleRep.restrict k (fromOrdinary D)).obj X)) :
    ∃ α : Type u, Nonempty (WeightBasis D X α) := by
  obtain ⟨n, b, d, hb⟩ := (typeOne_iff_basis D (X.ρ.comp (fromOrdinary D))).mp hX
  let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
  refine ⟨_, ⟨WeightBasis.ofToral hq (b.reindex e) (fun j => d (e.symm j)) ?_⟩⟩
  intro j i
  rw [Basis.reindex_apply]
  have h := hb (e.symm j) i
  rw [AlgHom.comp_apply, K, fromOrdinary_gen] at h
  exact h

end CatLib.QuantumGroup.Lusztig
