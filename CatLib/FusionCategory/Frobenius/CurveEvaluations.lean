/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:49:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FinitelyDefined

/-! # Extending coordinate evaluations across a finite list of denominators -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open Arrangement

variable {J k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    {p : ℕ} {z : J → K} {a : (J → Fin p) → K} {U : Finset J}
    {S : Finset (J → Fin p)} {D : Subring K} {L : IntermediateField k K}

open MvPolynomial IntermediateField Filter

variable {b : MvPolynomial J k} {f : PartialMap K E} {G : Filter (PartialMap K E)}

variable [Algebra k E] {v : J → E}

structure Realizes (k : Type) [Field k] [Algebra k K] [Algebra k E]
    (z : J → K) (v : J → E) (f : PartialMap K E) : Prop where
  full : Full f.dom
  base : poly (algebraMap k K) z ≤ f.dom
  eval : ∀ P : MvPolynomial J k, f.val (aeval z P) = aeval v P

theorem realize [IsAlgClosed E] (ind : AlgebraicIndependent k z)
    (ne : aeval v b ≠ 0) :
    ∃ f : PartialMap K E, Realizes k z v f ∧ (aeval z b)⁻¹ ∈ f.dom := by
  have nz : aeval z b ≠ 0 := by
    intro h
    exact ne (by rw [ind (h.trans (map_zero _).symm),map_zero])
  let u := Units.mk0 _ nz
  let A := poly (algebraMap k K) z
  have m : u.val ∈ A := ⟨b,rfl⟩
  let R := powers A u m
  have h : Parameters (algebraMap k K) z R b := by
    have le : A ≤ R := fun x hx => ⟨0,by simpa⟩
    exact ⟨ind,le,u,rfl,le,m,⟨1,by rw [pow_one,Units.mul_inv]; exact A.one_mem⟩,
      fun _ t => t⟩
  let _ := h.map.toAlgebra
  have := h.localization
  let ψ : R →+* E := IsLocalization.Away.lift (g := (aeval v).toRingHom)
    b (isUnit_iff_ne_zero.mpr ne)
  let S := integralClosure R K
  obtain ⟨φ,e⟩ := Affine.extend_to_integral (S := S)
    (show Injective (algebraMap R S) from fun _ _ t => Subtype.ext
      (congrArg (fun a : S => a.val) t)) ψ
  let g : PartialMap K E := ⟨S.toSubring,φ⟩
  have sub : R ≤ g.dom := fun x hx => integral_mem hx
  refine ⟨g,⟨fun x i => ?_,h.le.trans sub,fun P => ?_⟩,sub ?_⟩
  · exact isIntegral_trans (R := R) (A := S) x i
  · have w := e (h.map P)
    exact (g.on_mem (sub (h.map P).2)).trans (w.trans (IsLocalization.Away.lift_eq
      (g := (aeval v).toRingHom) (S := R) b (isUnit_iff_ne_zero.mpr ne) P))
  exact ⟨1,by rw [pow_one,show u.val = aeval z b from rfl,mul_inv_cancel₀ nz]; exact A.one_mem⟩

theorem Realizes.coord (m : Realizes k z v f) (i : J) :
    z i ∈ f.dom ∧ f.val (z i) = v i := by
  refine ⟨m.base (poly_coord _ _ _),?_⟩
  simpa using m.eval (X i)

theorem Realizes.scalar (m : Realizes k z v f) (a : k) :
    algebraMap k K a ∈ f.dom ∧ f.val (algebraMap k K a) = algebraMap k E a := by
  refine ⟨m.base (poly_scalar _ _ _),?_⟩
  simpa using m.eval (C a)

theorem Realizes.regular {V : ValuationSubring E} {x : J → k} (m : Realizes k z v f)
    (c : Parameters (algebraMap k K) z D b) (ctr : Center x V v)
    (base : ∀ a : k, algebraMap k E a ∈ V) (ne : aeval x b ≠ 0)
    (inv : (aeval z b)⁻¹ ∈ f.dom) : D ≤ f.dom ∧ ∀ d ∈ D, f.val d ∈ V := by
  obtain ⟨u,e,h⟩ := c.unit
  change u.val = aeval z b at e
  have hi : (u⁻¹).val ∈ f.dom := by rw [Units.val_inv_eq_inv_val,e]; exact inv
  have sub := h.contains m.base hi
  refine ⟨sub,fun d md => ?_⟩
  obtain ⟨n,P,g⟩ := h.clear d md
  change aeval z P = u.val ^ n * d at g
  have ok := (ctr.evaluate base P).1
  rw [← m.eval,g,f.mul (f.dom.pow_mem (m.base h.mem) _) (sub md),f.pow (m.base h.mem),
    e,m.eval] at ok
  have unit : V.valuation (aeval v b) = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).mpr (ctr.evaluate base b).1)
      (le_of_not_gt (fun lt => ne ((ctr.evaluate base b).2.mp lt)))
  rwa [← V.valuation_le_one_iff,map_mul,map_pow,unit,one_pow,one_mul,
    V.valuation_le_one_iff] at ok

end Axis

end CatLib.Frobenius.External.Companion.Specialization
