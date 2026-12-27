/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:16:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Cohomology.Permutation

/-! # Projective permutation modules from quotients

Averaging over the kernel produces a section of the map from the regular
representation to a module with a translation basis. Only the order of
the kernel must be nonzero in the field.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfCohomology.TranslationBasis
open CategoryTheory MonoidalCategory ModuleRep
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G] {A : Type} [Group A]
    {f : G →* A} {X : Diagonal k (MonoidAlgebra k G)}

local notation "H" => MonoidAlgebra k G
local notation "δ" => MonoidAlgebra.of k G

theorem projective (a : TranslationBasis k f X) (hf : Function.Surjective f)
    (nz : (Nat.card f.ker : k) ≠ 0) : Projective X := by
  classical
  obtain ⟨b,hb⟩ := a
  let U := (ofModule k H).obj X
  let N : ModuleCat.{u} H := X
  let := Fintype.ofFinite f.ker
  let c := (Nat.card f.ker : k)⁻¹
  let t := c • ∑ n : f.ker, δ n.val
  have eq (x y : G) (h : f x = f y) : δ x * t = δ y * t := by
    let n : f.ker := ⟨y⁻¹*x, by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]⟩
    unfold t
    rw [mul_smul_comm, mul_smul_comm, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft n) _ _ fun z => ?_
    change δ x * δ z.val = δ y * δ (y⁻¹*x*z.val)
    rw [← map_mul, ← map_mul, ← mul_assoc y, ← mul_assoc, mul_inv_cancel, one_mul]
  choose r hr using fun a => hf a
  let j : U.V →ₗ[k] H := b.constr k fun i => δ (r i) * t
  have sec (g : G) : j (b (f g)) = δ g * t := by
    exact (b.constr_basis k (fun i => δ (r i) * t) (f g)).trans (eq _ g (hr _))
  have comm (h : H) (x : U.V) : j (U.ρ h x) = h * j x := by
    induction h using MonoidAlgebra.induction_on with
    | of g =>
      have a : j.comp (U.ρ (δ g)) = (LinearMap.mulLeft k (δ g)).comp j := by
        apply b.ext
        intro i
        obtain ⟨z,rfl⟩ := hf i
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
        change j (((ofModule k H).obj X).ρ (δ g) _) = _
        rw [hb, ← map_mul, sec, sec, map_mul, mul_assoc]
      exact DFunLike.congr_fun a x
    | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, add_mul]
    | smul r x hx => rw [map_smul, LinearMap.smul_apply, map_smul, hx, smul_mul_assoc]
  let i : N →ₗ[H] H := { toFun := j, map_add' := j.map_add, map_smul' := comm }
  let p := LinearMap.toSpanSingleton H N (b 1)
  let l : H →ₗ[k] U.V := {
    toFun := p
    map_add' := p.map_add
    map_smul' := fun r x => by
      change p (r • x) = algebraMap k H r • p x
      rw [← p.map_smul, smul_eq_mul, Algebra.smul_def] }
  have lp (g : G) : l (δ g) = b (f g) := by
    have e := hb g 1
    rw [mul_one] at e
    exact e
  have split : l.comp j = LinearMap.id := by
    apply b.ext
    intro y
    obtain ⟨g,rfl⟩ := hf y
    rw [LinearMap.comp_apply, sec, LinearMap.id_apply]
    unfold t
    rw [mul_smul_comm, Finset.mul_sum, map_smul, map_sum]
    have e (n : f.ker) : l (δ g * δ n.val) = b (f g) := by
      rw [← map_mul, lp, map_mul, show f n.val = 1 from n.property, mul_one]
    simp_rw [e]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      ← Nat.card_eq_fintype_card, inv_smul_smul₀ nz]
  let : Module.Projective H N :=
    Module.Projective.of_split i p (LinearMap.ext fun x => DFunLike.congr_fun split x)
  exact ModuleCat.projective_of_categoryTheory_projective N

end CatLib.HopfCohomology.TranslationBasis
