/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The root-lattice generation argument is adapted from quantum-topology 4934c65.
-/
module

public import CatLib.HopfAlgebra.Quantum.Reducibility.Semisimple
public import CatLib.HopfAlgebra.Quantum.RootLatticeEquiv

/-! # Complete reducibility of finite-dimensional Drinfeld–Jimbo modules -/

@[expose] public section
namespace CatLib.QuantumGroup

variable {k I V : Type*} [Field k] {D : Datum k I}

/-- The distinguished elements generate the root lattice as an additive group. -/
theorem Datum.closure_range_root (D : Datum k I) :
    AddSubgroup.closure (Set.range D.rootLattice.root) = ⊤ := by
  refine eq_top_iff.mpr fun μ hμ => ?_
  clear hμ
  induction μ using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | single i n =>
    have h : Finsupp.single i n = n • D.rootLattice.root i := by
      simp [Datum.rootLattice, Finsupp.smul_single]
    rw [h]
    exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) n

variable [Fintype I] [IsAlgClosed k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Every finite-dimensional module of the finite-type quantum group is semisimple
over an algebraically closed field of characteristic different from two,
provided the quantum parameter has infinite order. No type-one hypothesis
on the module is needed. -/
theorem isSemisimpleModule_of_finiteDimensional [Module (U D) V] [IsScalarTower k (U D) V]
    (h₂ : (2 : k) ≠ 0) (hD : D.IsFiniteType) (hq : ¬ IsOfFinOrder D.q) :
    IsSemisimpleModule (U D) V := by
  let e := (rootLatticeEquiv D).symm
  have : RingHomSurjective e.toRingEquiv.toRingHom := ⟨e.surjective⟩
  let : Module D.rootLattice.AlgebraOf V := Module.compHom V e.toRingEquiv.toRingHom
  let : IsScalarTower k D.rootLattice.AlgebraOf V := ⟨by
    intro c a v
    change e (c • a) • v = c • e a • v
    rw [map_smul, smul_assoc]⟩
  let f : V →ₛₗ[e.toRingEquiv.toRingHom] V := {
    toFun := id
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  apply (f.isSemisimpleModule_iff_of_bijective Function.bijective_id).mp
  exact LatticeDatum.isSemisimpleModule_of_finiteDimensional h₂ hD
    (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, h⟩))
    D.closure_range_root

end CatLib.QuantumGroup
