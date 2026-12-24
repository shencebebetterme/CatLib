/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:14:58 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HarishChandra
public import CatLib.RepresentationTheory.CyclicDescent

/-! # Lowest weight representations of the finite quantum group -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Borel.Canonical
open Module HopfAlgebra Coalgebra WithConv SkewGeneration TriangularDecomposition CoradicalGenerators
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] {ι : Type*}
    {D : Datum k ι} (π : U D →ₐc[k] H)
variable [IsAlgClosed k] [FiniteDimensional k H] [Fintype ι] [DecidableEq ι]
    (pair : Paired π) {l : ℕ} (hq : IsPrimitiveRoot D.q l)
    (hd : ∀ i, (D.d i).Coprime l) (det : l.Coprime D.A.det.natAbs) (odd : Odd l)
    (surj : Function.Surjective π) (fin : D.A.IsFiniteCartan) (conn : D.A.IsIndecomposable)
    (powK : ∀ i, π (K D i)^l = 1)
    (large : (BialgHom.id k H).toAlgHom ≠ (Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H))

include pair hq hd det odd surj fin conn powK large

/-- The torus character produces a normalized coefficient before
any representation of the quantum group is given. -/
theorem lowest_form (hl : 1 < l) (w : ι → kˣ) (period : ∀ i, w i ^ l = 1) :
    ∃ c : H →ₗ[k] k, c 1 = 1 ∧ (∀ i x, c (π (E D i) * x) = 0) ∧
      (∀ i x, c (x * π (F D i)) = 0) ∧
      ∀ i x, c (x * π (K D i)) = c x * w i := by
  obtain ⟨e,he⟩ := pair
  let t := SkewPairing.opposite e he
  have hw (i : ι) := (diagonal_primitive D hq odd i (hd i)).ne_one hl
  let pos := side π true false hw t
  let neg := side π false true hw e
  have li : LinearIndependent k (layerVector π) :=
    layer_independent π hq hd det odd hl surj fin conn powK (BialgHom.id k H) large
  have survive (i : ι) : π (E D i) ≠ 0 := by
    simpa only [layerVector,GroupLike.val_one,one_mul,direction] using li.ne_zero (some (i,true),1)
  obtain ⟨χ,hχ⟩ := toral_character π surj hq hd det survive w period
  have bal : Balanced pos.split neg.split pos.incl neg.incl :=
    ⟨fun a => (pos.toral a).trans (neg.toral a).symm,product_surjective pos neg surj,
      (kernel_eq pos neg surj hw e t li).le⟩
  obtain ⟨c,one,up,dn,wt⟩ := torus_coefficient pos neg bal χ hw
  exact ⟨c,one,up,dn,fun i x => by rw [wt,hχ]⟩

theorem lowest_coefficient (hl : 1 < l) (w : ι → kˣ) (period : ∀ i, w i ^ l = 1)
    (f : U D →ₗ[k] k) (raise : ∀ i x, f (E D i * x) = 0)
    (lower : ∀ i x, f (x * F D i) = 0)
    (weight : ∀ i x, f (x * K D i) = f x * w i) :
    ∃ g : H →ₗ[k] k, ∀ x, g (π x) = f x := by
  obtain ⟨c,one,up,dn,wt⟩ :=
    lowest_form π pair hq hd det odd surj fin conn powK large hl w period
  let g := f 1 • c
  have eq : f = g.comp π.toLinearMap := by
    apply lowest_coefficient_ext w _ raise _ lower _ weight
    · intro i x
      change f 1 • c (π (x * K D i)) = f 1 • c (π x) * _
      rw [map_mul,wt,smul_eq_mul,smul_eq_mul,mul_assoc]
    · change f 1 = f 1 • c (π 1)
      rw [map_one π,one,smul_eq_mul,mul_one]
    · intro i y
      change f 1 • c (π (E D i * y)) = 0
      rw [map_mul,up,smul_zero]
    · intro i y
      change f 1 • c (π (y * F D i)) = 0
      rw [map_mul,dn,smul_zero]
  exact ⟨g,fun x => (LinearMap.congr_fun eq x).symm⟩

variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : U D →ₐ[k] End k V)

/-- A cyclic lowest vector and separating lowest coordinate suffice.
The representation is initially given on the ordinary presentation. -/
theorem lowest_descent (hl : 1 < l) (v : V) (f : V →ₗ[k] k)
    (w : ι → kˣ) (period : ∀ i, w i ^ l = 1)
    (raise : ∀ i y, f (ρ (E D i) y) = 0)
    (lower : ∀ i, ρ (F D i) v = 0)
    (weight : ∀ i, ρ (K D i) v = (w i : k) • v)
    (cyclic : ∀ y : V, ∃ a, ρ a v = y)
    (separates : ∀ y : V, (∀ a, f (ρ a y) = 0) → y = 0) :
    ∃ σ : H →ₐ[k] End k V, ∀ x, σ (π x) = ρ x := by
  let c : U D →ₗ[k] k := f.comp ((LinearMap.applyₗ v).comp ρ.toLinearMap)
  have up (i : ι) (x : U D) : c (E D i*x) = 0 := by
    change f (ρ (E D i*x) v) = 0
    rw [map_mul,End.mul_apply,raise]
  have dn (i : ι) (x : U D) : c (x*F D i) = 0 := by
    change f (ρ (x*F D i) v) = 0
    rw [map_mul,End.mul_apply,lower,map_zero,map_zero]
  have wt (i : ι) (x : U D) : c (x*K D i) = c x * w i := by
    change f (ρ (x*K D i) v) = f (ρ x v) * w i
    rw [map_mul,End.mul_apply,weight,map_smul,map_smul,smul_eq_mul,mul_comm]
  obtain ⟨g,comp⟩ := lowest_coefficient π pair hq hd det odd surj fin conn powK large hl w period c up dn wt
  exact cyclic_descent π.toAlgHom surj ρ v f cyclic separates (fun x hx =>
    (comp x).symm.trans (by rw [show π x = 0 from hx,map_zero]))

end CatLib.QuantumGroup.Borel.Canonical
