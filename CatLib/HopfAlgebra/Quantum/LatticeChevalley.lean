/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:35:10 +08:00
-/
module
public import CatLib.HopfAlgebra.Quantum.LatticeTriangular
public import CatLib.HopfAlgebra.Quantum.DrinfeldJimbo

/-! # The Chevalley involution for an extended torus -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.LatticeDatum

variable {I Λ k : Type*} [Field k] [AddCommGroup Λ] {D : Datum k I} (L : LatticeDatum D Λ)

/-- Extend the Chevalley involution to the torus by sending each lattice
element to its negative. -/
def chevalleyHom : L.AlgebraOf →ₐ[k] L.AlgebraOf :=
  L.liftOfIsRep (e := L.lowering) (f := L.raising) (g := fun μ => L.toral (-μ))
    ⟨L.isRep_generators.toIsPreRep.swap, L.isRep_generators.serre_f, L.isRep_generators.serre_e⟩

@[simp] theorem chevalleyHom_E (i : I) : L.chevalleyHom (L.raising i) = L.lowering i :=
  L.liftOfIsRep_E _ _

@[simp] theorem chevalleyHom_F (i : I) : L.chevalleyHom (L.lowering i) = L.raising i :=
  L.liftOfIsRep_F _ _

@[simp] theorem chevalleyHom_K (μ : Λ) : L.chevalleyHom (L.toral μ) = L.toral (-μ) :=
  L.liftOfIsRep_K _ _

theorem chevalleyHom_comp_ofRoot :
    L.chevalleyHom.comp L.ofRoot = L.ofRoot.comp (chevalley D) := by
  apply QuantumGroup.hom_ext
  intro i
  cases i <;> simp only [AlgHom.comp_apply, chevalley_gen, reflect]
  · exact L.chevalleyHom_E _
  · exact L.chevalleyHom_F _
  · rw [← K, ← Kinv, ofRoot_K, ofRoot_Kinv, chevalleyHom_K]
  · rw [← Kinv, ← K, ofRoot_Kinv, ofRoot_K, chevalleyHom_K, neg_neg]

theorem chevalleyHom_involutive : Function.Involutive L.chevalleyHom := by
  have eq : L.chevalleyHom.comp L.chevalleyHom = AlgHom.id k L.AlgebraOf := by
    apply L.hom_ext
    · intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      have h (x : U D) : L.chevalleyHom (L.ofRoot x) = L.ofRoot (chevalley D x) :=
        DFunLike.congr_fun (L.chevalleyHom_comp_ofRoot) x
      rw [h, h, chevalley_involutive]
    · simp
  exact fun x => DFunLike.congr_fun eq x

end CatLib.QuantumGroup.LatticeDatum
