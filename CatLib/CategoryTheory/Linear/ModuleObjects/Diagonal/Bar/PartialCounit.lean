/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:22:20 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Twists


/-! # Both partial counits of a twist are the same invertible scalar
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
variable (x : (H ⊗[k] H)ˣ)

/-- The common scalar, read off by applying both counits. -/
def weight : kˣ :=
  Units.map ((ε).comp (firstEps k H)).toMonoidHom x

theorem weight_apply : (weight x).val = ε (firstEps k H x.val) := rfl

theorem weight_eq :
    let A := units (algebra k H)
    A.σ 0 (A.σ 0 (binaryUnit k H x)) = weight x := by
  apply Units.ext
  change (algebra k H).σ 0 ((algebra k H).σ 0 (binary k H x.val)) = _
  rw [binary_firstEps, unary_counit]
  rfl

theorem counits_scalar (h : TwistEquation k x) :
    firstEps k H x.val = algebraMap k H (weight x).val ∧
    lastEps k H x.val = algebraMap k H (weight x).val := by
  have p := degeneracies ((binary_cycle x).mpr h)
  have e := weight_eq x
  dsimp only at e
  rw [e] at p
  constructor
  · have q := congrArg Units.val p.1
    change (algebra k H).σ 0 (binary k H x.val) = (algebra k H).δ (n := 0) 1 (weight x).val at q
    rw [binary_firstEps, constant_face] at q
    exact (unary k H).injective (q.trans ((unary k H).commutes _).symm)
  · have q := congrArg Units.val p.2
    change (algebra k H).σ 1 (binary k H x.val) = (algebra k H).δ (n := 0) 0 (weight x).val at q
    rw [binary_lastEps, constant_face] at q
    exact (unary k H).injective (q.trans ((unary k H).commutes _).symm)

theorem normalized_iff_weight (h : TwistEquation k x) :
    Normalized k x ↔ weight x = 1 := by
  have p := counits_scalar x h
  rw [Normalized, p.1, p.2, and_self]
  exact ⟨fun e => Units.ext ((Bialgebra.algebraMap_injective H) (e.trans (map_one _).symm)),
    fun e => by rw [e]; exact map_one _⟩

end CatLib.ModuleObjects.Diagonal.Bar
