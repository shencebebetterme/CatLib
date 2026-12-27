/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:45:25 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.LatticeHighest
public import CatLib.HopfAlgebra.Quantum.GLVector
public import CatLib.HopfAlgebra.Quantum.RootHighestString
public import Mathlib.Algebra.BigOperators.Pi

/-! # Uniqueness of a simple highest weight module for the general linear quantum group -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.GL
open CategoryTheory Hopf
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] (q : kˣ) {m : ℕ} (ok : (q:k) ≠ (q:k)⁻¹)
local notation "D" => Datum.typeA q m ok
local notation "L" => lattice q m ok
local notation "A" => AlgebraOf q m ok

/-- Highest weight convention for the general linear quantum group: the
individual toral coordinates act by the specified integral powers of q. -/
structure IsHighestWeight (l : Fin (m+1) → ℤ) (X : FDRep k A) : Prop where
  irreducible : IsIrreducibleRep X.ρ
  highest : ∃ x : X.V, x ≠ 0 ∧ (∀ i, X.ρ ((L).ofRoot (E D i)) x = 0) ∧
    ∀ j, X.ρ ((L).toral (Pi.single j 1)) x = (q:k) ^ l j • x

/-- The coordinate torus generators suffice to test stability of a line
under the whole lattice. -/
theorem toral_line {V : Type*} [AddCommGroup V] [Module k V] (R : A →ₐ[k] Module.End k V)
    (x : V) (hx : ∀ j, ∃ c : kˣ, R ((L).toral (Pi.single j 1)) x = (c:k) • x)
    (μ : Fin (m+1) → ℤ) : ∃ c : k, R ((L).toral μ) x = c • x := by
  let U : AddSubgroup (Fin (m+1) → ℤ) :=
    { carrier := {a | ∃ c : kˣ, R ((L).toral a) x = (c:k) • x}
      zero_mem' := ⟨1, by rw [LatticeDatum.toral_zero, map_one, Units.val_one, one_smul]; rfl⟩
      add_mem' := by
        rintro a b ⟨c, hc⟩ ⟨d, hd⟩
        exact ⟨c*d, by rw [LatticeDatum.toral_add, map_mul, Module.End.mul_apply,
          hd, map_smul, hc, smul_smul, mul_comm, Units.val_mul]⟩
      neg_mem' := by
        rintro a ⟨c, hc⟩
        refine ⟨c⁻¹, ?_⟩
        have e : x = ((c⁻¹:kˣ):k) • R ((L).toral a) x := by
          rw [hc, smul_smul, Units.inv_mul, one_smul]
        calc
          _ = R ((L).toral (-a)) (((c⁻¹:kˣ):k) • R ((L).toral a) x) := congrArg _ e
          _ = _ := by rw [map_smul, ← Module.End.mul_apply, ← map_mul, ← LatticeDatum.toral_add,
            neg_add_cancel, LatticeDatum.toral_zero, map_one, Module.End.one_apply] }
  have hm : μ ∈ U := by
    rw [← Finset.univ_sum_single μ]
    refine U.sum_mem fun i _ => ?_
    have h := U.zsmul_mem (show Pi.single i 1 ∈ U from hx i) (μ i)
    have e : μ i • (Pi.single i 1 : Fin (m+1) → ℤ) = Pi.single i (μ i) := by
      ext j
      simp [Pi.single_apply]
    rwa [e] at h
  obtain ⟨c, hc⟩ := hm
  exact ⟨c, hc⟩

variable {q ok}

theorem IsHighestWeight.nonempty_iso (h : ∀ d : ℕ, 0 < d → (q:k) ^ d ≠ 1)
    {l : Fin (m+1) → ℤ} {X Y : FDRep k A}
    (hx : IsHighestWeight q ok l X) (hy : IsHighestWeight q ok l Y) : Nonempty (X ≅ Y) := by
  obtain ⟨x, hnx, ex, tx⟩ := hx.highest
  obtain ⟨y, hny, ey, ty⟩ := hy.highest
  refine LatticeDatum.nonempty_iso_of_highest («L» := L) (fun j => -(j.val : ℤ)) ?_
    h hx.irreducible hy.irreducible hnx hny ⟨toral_line q ok _ _ ?_, ?_⟩
  · intro i
    change -((i.castSucc.val : ℤ)) - -((i.succ.val : ℤ)) = 1
    simp
  · intro j
    refine ⟨q ^ l j, ?_⟩
    rw [Units.val_zpow_eq_zpow_val]
    exact Prod.ext (tx j) (ty j)
  · intro i
    exact Prod.ext (ex i) (ey i)


/-- The general linear highest weight is dominant, even for modules outside
the tensor powers. -/
theorem IsHighestWeight.antitone (h : ∀ d : ℕ, 0 < d → (q:k) ^ d ≠ 1)
    {l : Fin (m+1) → ℤ} {X : FDRep k A} (hx : IsHighestWeight q ok l X) :
    Antitone l := by
  obtain ⟨x, hnx, ex, tx⟩ := hx.highest
  refine Fin.antitone_iff_succ_le.mpr fun i => sub_nonneg.mp ?_
  have hp : (D).param i = q := by simp [Datum.param, Datum.typeA, CartanDatum.typeA]
  refine dominant_at D (X.ρ.comp (L).ofRoot) i (x := x) ?_ (by rw [hp]; exact h) hnx (ex i)
  rw [hp, AlgHom.comp_apply, LatticeDatum.ofRoot_K, weight_eq]
  let a : Fin (m+1) → ℤ := Pi.single i.castSucc 1
  let b : Fin (m+1) → ℤ := Pi.single i.succ 1
  have hb : X.ρ ((L).toral (-b)) x = (q:k) ^ (-l i.succ) • x := by
    have he : x = (q:k) ^ (-l i.succ) • X.ρ ((L).toral b) x := by
      rw [tx, smul_smul, ← zpow_add₀ q.ne_zero, neg_add_cancel, zpow_zero, one_smul]
    calc
      _ = X.ρ ((L).toral (-b)) ((q:k) ^ (-l i.succ) • X.ρ ((L).toral b) x) := congrArg _ he
      _ = _ := by rw [map_smul, ← Module.End.mul_apply, ← map_mul, ← LatticeDatum.toral_add,
          neg_add_cancel, LatticeDatum.toral_zero, map_one, Module.End.one_apply]
  change X.ρ ((L).toral (a - b)) x = _
  rw [sub_eq_add_neg, LatticeDatum.toral_add, map_mul, Module.End.mul_apply, hb, map_smul,
    tx, smul_smul, ← zpow_add₀ q.ne_zero, add_comm (-l i.succ), ← sub_eq_add_neg]

end CatLib.QuantumGroup.GL
