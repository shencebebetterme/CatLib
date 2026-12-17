/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:56:34 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TraceRadical
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-! # Canonical copairings for a cyclic linear trace

Douglas–Reutter, Definition 2.3.13 and §3.3. The copairing is
constructed without a basis, then identified with the sum over any
basis and its trace-dual. Its two triangle identities use tensor
contraction on the two spaces separately.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped TensorProduct

namespace TwoCategory.StateSum.TenJ
variable {k U V : Type*} [Field k] [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
    (p : V →ₗ[k] U →ₗ[k] k) [p.IsPerfPair] [FiniteDimensional k U]

/-- Contract the second leg of `U ⊗ V` against the input in `U`. -/
def resolve : U ⊗[k] V ≃ₗ[k] (U →ₗ[k] U) :=
  (TensorProduct.comm k U V).trans ((TensorProduct.congr p.toPerfPair
    (LinearEquiv.refl k U)).trans (dualTensorHomEquiv k U U))

@[simp] theorem resolve_tmul (u : U) (v : V) (x : U) :
    resolve p (u ⊗ₜ[k] v) x = p v x • u := rfl

/-- The unique tensor whose contraction on `U` gives the identity. -/
def cup : U ⊗[k] V := (resolve p).symm LinearMap.id

/-- The first snake, contracting the negative leg. -/
@[simp] theorem resolve_cup : resolve p (cup p) = LinearMap.id :=
  (resolve p).apply_symm_apply _

/-- Any basis and its trace dual yield exactly the canonical tensor. -/
theorem cup_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k U) :
    cup p = ∑ i, b i ⊗ₜ[k] p.toPerfPair.symm (b.coord i) := by
  apply (resolve p).injective
  rw [resolve_cup, map_sum]
  ext x
  simp only [LinearMap.sum_apply, resolve_tmul, LinearMap.apply_symm_toPerfPair_self]
  exact (b.sum_repr x).symm

section
variable [FiniteDimensional k V]

/-- Pairing a contracted vector with a covector slides contraction
to the opposite leg. -/
theorem slide (z : U ⊗[k] V) (u : U) (v : V) :
    p v (resolve p z u) = p (resolve p.flip (TensorProduct.comm k U V z) v) u := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul x y => simp [mul_comm]

/-- The second snake, contracting the positive leg. -/
@[simp] theorem resolve_flip_cup :
    resolve p.flip (TensorProduct.comm k U V (cup p)) = LinearMap.id := by
  ext v
  apply (LinearMap.IsPerfPair.bijective_left p).injective
  ext u
  rw [← slide, resolve_cup]
  rfl

theorem cup_flip : TensorProduct.comm k U V (cup p) = cup p.flip := by
  apply (resolve p.flip).injective
  rw [resolve_flip_cup, resolve_cup]

end

variable {U' V' : Type*} [AddCommGroup U'] [AddCommGroup V'] [Module k U'] [Module k V']
    [FiniteDimensional k U'] (q : V' →ₗ[k] U' →ₗ[k] k) [q.IsPerfPair]
    (f : U ≃ₗ[k] U') (g : V ≃ₗ[k] V') (h : ∀ u v, q (g v) (f u) = p v u)

include h in
theorem resolve_congr (z : U ⊗[k] V) (u : U) :
    resolve q (TensorProduct.map f.toLinearMap g.toLinearMap z) (f u) = f (resolve p z u) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul x y => simp [h]

include h in
/-- A pair of isometries for the pairing preserves its copairing. -/
theorem cup_congr :
    TensorProduct.map f.toLinearMap g.toLinearMap (cup p) = cup q := by
  apply (resolve q).injective
  ext u
  obtain ⟨v,rfl⟩ := f.surjective u
  rw [resolve_congr p q f g h, resolve_cup, resolve_cup]
  rfl

end TwoCategory.StateSum.TenJ

namespace CyclicTrace
variable {k C : Type*} [Field k] [Category* C] [Preadditive C] [Linear k C]
    (t : CyclicTrace k C k) (X Y : C)

/-- The pairing on opposite morphisms, negative first. -/
def contraction : (Y ⟶ X) →ₗ[k] (X ⟶ Y) →ₗ[k] k :=
  (t.tr Y).compRight k ∘ₗ Linear.comp Y X Y

theorem contraction_apply (v : Y ⟶ X) (u : X ⟶ Y) :
    t.contraction X Y v u = t.tr X (u ≫ v) := t.cyclic v u

theorem contraction_flip : (t.contraction X Y).flip = t.contraction Y X := by
  ext u v
  exact t.cyclic v u

theorem contraction_ker : LinearMap.ker (t.contraction X Y) = t.radical Y X := by
  ext v
  exact ⟨fun h u => LinearMap.congr_fun (LinearMap.mem_ker.mp h) u,
    fun h => LinearMap.mem_ker.mpr (LinearMap.ext h)⟩

/-- Trivial radicals in both directions suffice for a perfect trace
pairing as soon as one hom is finite dimensional. -/
theorem perfect [FiniteDimensional k (X ⟶ Y)]
    (h : t.radical X Y = ⊥) (h' : t.radical Y X = ⊥) :
    (t.contraction X Y).IsPerfPair := by
  apply LinearMap.IsPerfPair.of_injective'
  · rw [← LinearMap.ker_eq_bot, contraction_ker, h']
  · rw [contraction_flip, ← LinearMap.ker_eq_bot, contraction_ker, h]

open TwoCategory.StateSum.TenJ

variable {X Y} {X' Y' : C} (f : X ≅ X') (g : Y ≅ Y')

/-- The two endpoint changes cancel in the trace. -/
theorem contraction_congr (u : X ⟶ Y) (v : Y ⟶ X) :
    t.contraction X' Y' (Linear.homCongr k g f v) (Linear.homCongr k f g u) =
      t.contraction X Y v u := by
  rw [contraction_apply, contraction_apply, Linear.homCongr_apply, Linear.homCongr_apply]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [t.cyclic f.inv]
  simp

/-- Endpoint changes preserve the copairing on opposite homs. -/
theorem copairing_congr [FiniteDimensional k (X ⟶ Y)] [FiniteDimensional k (X' ⟶ Y')]
    [(t.contraction X Y).IsPerfPair] [(t.contraction X' Y').IsPerfPair] :
    TensorProduct.map (Linear.homCongr k f g).toLinearMap (Linear.homCongr k g f).toLinearMap
      (cup (t.contraction X Y)) = cup (t.contraction X' Y') :=
  cup_congr _ _ _ _ (t.contraction_congr f g)

end CyclicTrace
end CatLib
