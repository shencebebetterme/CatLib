/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:16:49 +08:00
-/
module

public import CatLib.AlgebraicGeometry.RegularFamily
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Testing regularity of maps by separating coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.Affine.Parameters

variable {k B X T V : Type*} [Field k] [CommRing B] [Algebra k B]
    [AddCommGroup V] [Module k V] (P : Parameters k B X T)

/-- The coordinates for which a family has regular values and the
prescribed first derivatives form a linear subspace of the dual. -/
def regularCoordinates (v : X → V) (d : T → V) : Submodule k (Module.Dual k V) where
  carrier := {l | ∃ b : B, (∀ x, P.eval x b = l (v x)) ∧
    ∀ t, (P.tangent t b).snd = l (d t)}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨b,hb,db⟩ ⟨c,hc,dc⟩
    exact ⟨b+c, by simp [hb,hc], by simp [db,dc]⟩
  smul_mem' := by
    rintro r f ⟨b,hb,db⟩
    exact ⟨r • b, by simp [hb], by simp [db]⟩

variable {P}

/-- On a finite-dimensional target one may check regularity and its
differential after applying any jointly injective family of linear maps. -/
theorem Regular.of_separating [FiniteDimensional k V] {v : X → V} {d : T → V}
    {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (f : ∀ i, V →ₗ[k] W i) (sep : ∀ z, (∀ i, f i z = 0) → z = 0)
    (h : ∀ i, P.Regular (fun x => f i (v x)) (fun t => f i (d t))) : P.Regular v d := by
  let L := P.regularCoordinates v d
  have hL : L.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun z hz => sep z fun i => ?_
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro l
    exact (Submodule.mem_dualCoannihilator z).mp hz (l.comp (f i)) (h i l)
  have ht : L = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := L), hL, Submodule.dualAnnihilator_bot]
  intro l
  exact show l ∈ L by rw [ht]; exact Submodule.mem_top

/-- Two regular families agreeing pointwise have equal first derivatives. -/
theorem Regular.congr_derivative {v w : X → V} {d e : T → V} (h : P.Regular v d)
    (g : P.Regular w e) (hw : ∀ x, v x = w x) : d = e :=
  h.ext_derivative (funext hw ▸ g)

end CatLib.Affine.Parameters
