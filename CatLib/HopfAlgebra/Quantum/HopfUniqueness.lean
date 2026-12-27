/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:29:14 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DrinfeldJimbo

/-! # Uniqueness of the Drinfeld–Jimbo Hopf algebra structure

The three structure maps are determined by their values on E, F and K.
Fixing the algebra of the presentation lets us compare the Hopf structures
themselves.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type*} [Field k] (D : Datum k ι)

/-- EGNO 5.7.2 as uniqueness of a bundled Hopf structure. Values on the
inverse toral generators follow from those on the toral generators. -/
theorem existsUnique_hopfAlgebra :
    ∃! H : HopfAlgebra k (U D), H.toAlgebra = (inferInstance : Algebra k (U D)) ∧
      letI := H.toAlgebra
      ∀ i, H.comul (E D i) = E D i ⊗ₜ[k] K D i + (1 : U D) ⊗ₜ[k] E D i ∧
        H.comul (F D i) = F D i ⊗ₜ[k] (1 : U D) + Kinv D i ⊗ₜ[k] F D i ∧
        H.comul (K D i) = K D i ⊗ₜ[k] K D i ∧
        H.counit (E D i) = 0 ∧ H.counit (F D i) = 0 ∧ H.counit (K D i) = 1 ∧
        H.antipode (E D i) = -(E D i * Kinv D i) ∧
        H.antipode (F D i) = -(K D i * F D i) ∧ H.antipode (K D i) = Kinv D i := by
  refine ⟨hopfAlgebra D, ⟨rfl, fun i =>
    ⟨comul_gen D (.E i), comul_gen D (.F i), comul_gen D (.K i),
     counit_gen D (.E i), counit_gen D (.F i), counit_gen D (.K i),
     antipode_gen D (.E i), antipode_gen D (.F i), antipode_gen D (.K i)⟩⟩, ?_⟩
  rintro G ⟨hA, h⟩
  -- Identify the underlying algebra before comparing its linear maps.
  let H := G
  rcases G with @⟨@⟨@⟨alg, coalg, _, _, _, _⟩, s⟩, _, _⟩
  change alg = (hopfAlgebra D).toAlgebra at hA
  subst alg
  simp only [forall_and] at h
  obtain ⟨dE, dF, dK, eE, eF, eK, sE, sF, sK⟩ := h
  obtain ⟨hΔ, hε, hS⟩ := unique D (@Bialgebra.comulAlgHom k (U D) _ _ H.toBialgebra)
    (@Bialgebra.counitAlgHom k (U D) _ _ H.toBialgebra)
    (@HopfAlgebra.antipodeAlgHomOp k (U D) _ _ H)
    dE dF dK eE eF eK (fun i => congrArg MulOpposite.op (sE i))
    (fun i => congrArg MulOpposite.op (sF i)) (fun i => congrArg MulOpposite.op (sK i))
  have hc : coalg = (bialgebra D).toCoalgebra := by
    have e₁ : coalg.comul = (bialgebra D).comul := congrArg AlgHom.toLinearMap hΔ
    have e₂ : coalg.counit = (bialgebra D).counit := congrArg AlgHom.toLinearMap hε
    rcases coalg with @⟨@⟨d, c⟩, _, _, _⟩
    change d = _ at e₁
    change c = _ at e₂
    subst d c
    rfl
  have hs : s = (hopfAlgebra D).antipode := by
    ext x
    exact MulOpposite.op_injective (DFunLike.congr_fun hS x)
  subst coalg s
  rfl

end CatLib.QuantumGroup
