/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.LinearAlgebra.IntegralForm.Presentation
public import Mathlib.Algebra.Module.ZMod

/-! # Characters of an integral presentation

The transpose relations compute homomorphisms to any abelian group. For cyclic
coefficients this specializes to the linear kernel of the reduced transpose.
-/

@[expose] public section
noncomputable section
namespace Matrix

open scoped Matrix

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {A : Matrix ι ι ℤ}
  {φ : (ι → ℤ) →+ G}

/-- Evaluating a homomorphism on the presentation generators identifies it with
a tuple satisfying the transpose relations. The target need not be cyclic or finite. -/
def Presents.homEquiv (hφ : A.Presents φ) (T : Type*) [AddCommGroup T] :
    (G →+ T) ≃ {y : ι → T // ∀ j, ∑ i, A i j • y i = 0} := by
  classical
  let res (f : G →+ T) (i : ι) := f (φ (Pi.single i 1))
  have hval (f : G →+ T) (v : ι → ℤ) : f (φ v) = ∑ i, v i • res f i := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_zsmul, res]
  have hmem (f : G →+ T) (j : ι) : ∑ i, A i j • res f i = 0 := by
    have he := hval f (A *ᵥ Pi.single j 1)
    rw [(hφ.ker _).2 ⟨_, rfl⟩, map_zero, mulVec_single_one] at he
    exact he.symm
  refine Equiv.ofBijective (fun f => ⟨res f, hmem f⟩) ⟨fun f g h => ?_, fun c => ?_⟩
  · refine AddMonoidHom.ext fun a => ?_
    obtain ⟨v, rfl⟩ := hφ.surjective a
    have h' : res f = res g := congrArg Subtype.val h
    rw [hval, hval, h']
  · let f : (ι → ℤ) →+ T :=
      { toFun := fun v => ∑ i, v i • c.1 i
        map_zero' := by simp
        map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib] }
    have hf : φ.ker ≤ f.ker := fun v hv => by
      obtain ⟨u, rfl⟩ := (hφ.ker v).1 hv
      change ∑ i, (A *ᵥ u) i • c.1 i = 0
      simp only [mulVec, dotProduct, Finset.sum_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      simp_rw [mul_comm (A _ j), mul_smul, ← Finset.smul_sum, c.2 j, smul_zero]
    refine ⟨φ.liftOfSurjective hφ.surjective ⟨f, hf⟩, Subtype.ext (funext fun i => ?_)⟩
    show φ.liftOfSurjective hφ.surjective ⟨f, hf⟩ (φ (Pi.single i 1)) = c.1 i
    rw [AddMonoidHom.liftOfSurjective]
    refine (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _).trans ?_
    simp [f, Pi.single_apply]

theorem Presents.homEquiv_apply [de : DecidableEq ι] (hφ : A.Presents φ)
    {T : Type*} [AddCommGroup T] (f : G →+ T) (i : ι) :
    (hφ.homEquiv T f).val i = f (φ (Pi.single i 1)) := by
  rw [Subsingleton.elim de (Classical.typeDecidableEq ι)]
  rfl

/-- A character modulo `m` is determined by its values on the generators, subject to
the relations of the presentation. -/
def Presents.zmodHomEquiv (hφ : A.Presents φ) (m : ℕ) :
    (G →+ ZMod m) ≃ₗ[ZMod m] LinearMap.ker (Aᵀ.map (Int.cast : ℤ → ZMod m)).mulVecLin := by
  let e : (G →+ ZMod m) ≃ LinearMap.ker (Aᵀ.map (Int.cast : ℤ → ZMod m)).mulVecLin :=
    (hφ.homEquiv (ZMod m)).trans (Equiv.subtypeEquivRight fun y => by
      change (∀ j, ∑ i, A i j • y i = 0) ↔
        y ∈ LinearMap.ker (Aᵀ.map (Int.cast : ℤ → ZMod m)).mulVecLin
      simp only [LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply, mulVec,
        dotProduct, map_apply, transpose_apply, zsmul_eq_mul])
  exact { e with
    map_add' := fun _ _ => Subtype.ext rfl
    map_smul' := fun _ _ => Subtype.ext rfl }

end Matrix
