/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:39:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.WeilPolynomials

/-! # Tame determinant-one systems over the finite-depth quotients
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open IsLocalRing Module External.Companion Filter Topology
open External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
variable {p ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] [Finite k]
open Rational
variable {V : Type} [AddCommGroup V] [Module (SeriesClosure ℓ) V]
    [FiniteDimensional (SeriesClosure ℓ) V]
    {ρ : Representation (SeriesClosure ℓ) (Rational.geometric k) V}

namespace ArithmeticCuts
open Polynomial
variable {A : ThreePointSystem ℓ p k V ρ} (B : ArithmeticCuts A)
variable {d : ℕ} (e : Slots ℓ V ⊕ Fin 1 ≃ Fin d)

def normalized (n : ℕ) : MRep (absolute k) (Fin d) (seriesCut ℓ n) := normalizedRep (B.rep n) e

theorem normalized_one (n : ℕ) {g : absolute k} (h : B.rep n g = 1) :
    B.normalized e n g = 1 :=
  (normalized_congr (B.rep n) e (h.trans (map_one _).symm)).trans (map_one _)

theorem open_kernel (n : ℕ) : IsOpen ((B.normalized e n).ker : Set (absolute k)) := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  exact (B.locally n g).mono fun y t =>
    (normalized_congr (B.rep n) e t).trans (show B.normalized e n g = 1 from hg)

theorem unramified_normalized (n : ℕ) : Unramified k (B.normalized e n) :=
  fun g h => B.normalized_one e n (B.unramified n g h)

theorem tame (n : ℕ) (g : Rational.geometric k) (h : Primary p (includeGeo k g)) :
    B.normalized e n (includeGeo k g) = 1 := by
  have y : Primary p g := by
    apply (closed_embedding k).isInducing.tendsto_nhds_iff.mpr
    simp only [Function.comp_def,map_one,map_pow]
    exact h
  have q : ρ g = 1 := by
    obtain ⟨P,η,τ,j,a,c,_,_,_,w⟩ := A.tame
    rw [w,MonoidHom.comp_apply,a _ (y.map η c),map_one]
  apply B.normalized_one e n
  rw [B.restriction,B.basis.trivial (T := A.unit.unit) q,map_one]

end ArithmeticCuts

end CatLib.Frobenius.Deformation
