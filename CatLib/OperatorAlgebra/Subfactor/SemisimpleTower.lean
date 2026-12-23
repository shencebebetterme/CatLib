/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:42:24 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.CentralVectors
public import CatLib.CategoryTheory.LinearAdjunction
public import Mathlib.RingTheory.Artinian.Ring

/-! # Finite semisimplicity of the endomorphism tower before assuming finite depth -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open CategoryTheory Category ModuleEilenbergWatts MonoidalCategory
open scoped ModuleCat Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {N M : Type} [CStarAlgebra N] [CStarAlgebra M] (P : Inclusion N M)

namespace Compatible
variable {X : CentralBimodule ℂ N} {D : Frame X.V} (d : Compatible X D)

include P in
theorem nilpotent {f : End X} (h : D.Adj D f.asHom.hom f.asHom.hom)
    (hn : IsNilpotent f) : f = 0 := by
  have sq (u : End X) (e : D.Adj D u.asHom.hom u.asHom.hom) (t : u ^ 2 = 0) : u = 0 := by
    rw [pow_two] at t
    exact End.ext (CentralBimodule.hom_ext (e.eq_zero P
      (congrArg (fun g : End X => g.asHom.hom) t)))
  obtain ⟨n,hz⟩ := hn
  have power (i : ℕ) : D.Adj D (f^(2^i)).asHom.hom (f^(2^i)).asHom.hom := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      rw [pow_succ,pow_mul,pow_two]
      exact ih.comp ih
  have desc (i : ℕ) (e : f ^ (2^i) = 0) : f = 0 := by
    induction i with
    | zero => simpa using e
    | succ i ih =>
      rw [pow_succ,pow_mul] at e
      exact ih (sq _ (power i) e)
  exact desc n (pow_eq_zero_of_le (Nat.lt_two_pow_self (n:=n)).le hz)

include P d in
theorem semisimple [FiniteDimensional ℂ (End X)] : IsSemisimpleRing (End X) := by
  let : IsArtinianRing (End X) := isArtinian_of_tower ℂ inferInstance
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply eq_bot_iff.mpr
  intro f hf
  obtain ⟨g,h⟩ := d.adjoint d f.asHom
  let u := End.of g * f
  have hu : u ∈ Ring.jacobson (End X) := Ideal.mul_mem_left _ _ hf
  obtain ⟨n,hn⟩ := IsSemiprimaryRing.isNilpotent (R:=End X)
  have en := Ideal.pow_mem_pow hu n
  rw [hn] at en
  have t : u = 0 := nilpotent P (D:=D) (h.comp h.symm) ⟨n,Ideal.mem_bot.mp en⟩
  exact Ideal.mem_bot.mpr (End.ext (CentralBimodule.hom_ext
    (h.eq_zero P (congrArg (fun a : End X => a.asHom.hom) t))))

end Compatible

namespace Basis
variable {P} (B : Basis P)

theorem hom_finite (n m : ℕ) :
    FiniteDimensional ℂ (tensorPowerObject B.canonical n ⟶ tensorPowerObject B.canonical m) := by
  induction n generalizing m with
  | zero => exact (B.power_compatible m).finite P
  | succ n ih =>
    have : FiniteDimensional ℂ (tensorPowerObject B.canonical n ⟶
        (tensorLeft B.canonical).obj (tensorPowerObject B.canonical m)) := ih (m+1)
    exact Module.Finite.equiv (LinearAdjunction.homEquiv ℂ
      (tensorLeftAdjunction B.canonical B.canonical)
      (tensorPowerObject B.canonical n) (tensorPowerObject B.canonical m))

theorem power_dim (n : ℕ) :
    Frame.dim P (B.powerFrame n) = B.index ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact Frame.unit_dim _
  | succ n ih =>
    rw [Frame.dim_eq P (B.powerFrame (n+1)) (B.frameAction (B.powerFrame n))
      (B.actionIso (tensorPowerObject B.canonical n)),B.scaling (B.powerFrame n),ih,pow_succ']

theorem hom_bound (n m : ℕ) :
    (Module.finrank ℂ (tensorPowerObject B.canonical n ⟶ tensorPowerObject B.canonical m) : ℝ)
      ≤ B.index ^ (m+n) := by
  induction n generalizing m with
  | zero =>
    rw [Nat.add_zero,← B.power_dim]
    exact (B.power_compatible m).bound P
  | succ n ih =>
    let e := LinearAdjunction.homEquiv ℂ (tensorLeftAdjunction B.canonical B.canonical)
      (tensorPowerObject B.canonical n) (tensorPowerObject B.canonical m)
    rw [show m + (n+1) = m+1+n by omega]
    convert ih (m+1) using 2
    exact congrArg Nat.cast e.finrank_eq.symm

theorem end_power (n : ℕ) :
    FiniteDimensional ℂ (End (tensorPowerObject B.canonical n)) ∧
    IsSemisimpleRing (End (tensorPowerObject B.canonical n)) := by
  have := B.hom_finite n n
  have h : FiniteDimensional ℂ (End (tensorPowerObject B.canonical n)) :=
    End.linearEquiv.symm.finiteDimensional
  exact ⟨h,(B.power_compatible n).semisimple P⟩

end Basis
end CatLib.Subfactor
