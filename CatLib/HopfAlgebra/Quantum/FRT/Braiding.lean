/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:42:51 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FRT
public import CatLib.HopfAlgebra.LeftComodule.Braiding

/-! # The braiding of the FRT comodule category -/

@[expose] public section
noncomputable section
namespace CatLib.FRTAlgebra
open CategoryTheory LeftComod Coalgebra TensorProduct

universe u

/-- An invertible solution of the quantum Yang–Baxter equation fixes a
unique braiding on all left comodules of its FRT bialgebra. The test
is on the generating coefficients of two copies of the regular object. -/
theorem existsUnique_braiding {k : Type u} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Type*} [AddCommGroup V] [Module k V] (b : Module.Basis ι k V)
    {R : Module.End k (V ⊗[k] V)} (h : IsQuantumYangBaxter R) (hu : IsUnit R) :
    let M := LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) R
    let A := FRTAlgebra M
    let X := regular k A
    ∃! c : BraidedCategory (LeftComod k A), ∀ i j a d,
      LinearMap.mul' k k (TensorProduct.map counit counit
        ((c.braiding X X).hom.1 (gen M a d ⊗ₜ[k] gen M i j))) = M (i,a) (j,d) := by
  intro M A X
  let e := braidingEquiv k A
  obtain ⟨q,hq,unique⟩ := existsUnique_form b h hu
  refine ⟨e q, fun i j a d => ?_, fun c hc => e.symm_apply_eq.mp (unique (e.symm c) ?_)⟩
  · exact (read_form (e q) q (braidingEquiv_apply q) _ _).symm.trans (hq i j a d)
  · exact fun i j a d => (braidingEquiv_symm_apply c _ _).trans (hc i j a d)

end CatLib.FRTAlgebra
