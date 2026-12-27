/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:40:56 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SchurWeyl.ShapeSupport
public import CatLib.BraidGroup.Hecke.Seminormal.Jimbo

/-! # A multiplicity-free Jimbo decomposition

The quantum general linear algebra acts on the multiplicity spaces with
full image, by the centralizer theorem. The simultaneous action of the
quantum group and the Hecke algebra thus splits into pairwise distinct
irreducible external tensor products.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.GL

open CategoryTheory Hopf HeckeAlgebra HeckeAlgebra.Seminormal QuantumSchurWeyl
open scoped TensorProduct DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {k : Type*} [Field k] (q : kˣ) (m n : ℕ) (ok : (q:k) ≠ (q:k)⁻¹)
  (hg : IsGeneric ((q:k) * q))
local notation "dN" => (m+1)
local notation "A" => AlgebraOf q m ok
local notation "H" => HeckeAlgebra k ((q:k) - ((q⁻¹ : kˣ):k)) 1 n
local notation "π" => tensorPowerRep (vectorRep q m ok) n
local notation "σ" => jimboHecke q dN n

/-- The tensor power as a finite-dimensional module. -/
def vectorPower : FDRep k A where
  V := ⨂[k]^n (Fin dN → k)
  ρ := π

theorem commute_squareAction (x : A) :
    ∀ r, Commute (π x) (squareAction q dN n r) :=
  fun r => hecke_gl_commute q m n ok x (jimboEquiv q n r)

variable {m n}

/-- The Schur module is the image of a diagonal matrix unit. -/
def schurModule (μ : Shapes dN n) : FDRep k A :=
  (vectorPower q m n ok).sub (schurSpace q hg μ)
    fun x _ hy => mem_schurSpace_of_commute q hg (commute_squareAction q m n ok x) μ hy

theorem schurModule_nontrivial (μ : Shapes dN n) : Nontrivial (schurModule q ok hg μ).V :=
  schurSpace_nontrivial q hg μ

/-- The quantum group acts through every simultaneous family of linear
endomorphisms on the Schur modules. -/
theorem schurModule_joint (h : ∀ d : ℕ, 0 < d → (q:k) ^ d ≠ 1)
    (f : ∀ μ : Shapes dN n, Module.End k (schurModule q ok hg μ).V) :
    ∃ x, ∀ μ, (schurModule q ok hg μ).ρ x = f μ := by
  obtain ⟨x, hx, he⟩ := schurSpace_extend (N := dN) (n := n) q hg f
  have hmem : x ∈ (π).range := by
    rw [range_eq_centralizer_hecke q m n ok h, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨r, rfl⟩
    exact (hx r).eq.symm
  obtain ⟨a, rfl⟩ := hmem
  exact ⟨a, fun μ => LinearMap.ext fun w => Subtype.ext (he μ w)⟩

theorem schurModule_irreducible (h : ∀ d : ℕ, 0 < d → (q:k) ^ d ≠ 1)
    (μ : Shapes dN n) : IsIrreducibleRep (schurModule q ok hg μ).ρ := by
  have := schurModule_nontrivial q ok hg μ
  exact isIrreducibleRep_of_surjective <|
    FDRep.surjective_of_joint (V := schurModule q ok hg) (schurModule_joint q ok hg h) μ

theorem schurModule_pairwise (h : ∀ d : ℕ, 0 < d → (q:k) ^ d ≠ 1) :
    Pairwise fun μ ν : Shapes dN n => IsEmpty (schurModule q ok hg μ ≅ schurModule q ok hg ν) := by
  have := schurModule_nontrivial (m := m) (n := n) q ok hg
  exact FDRep.pairwise_of_joint (V := schurModule q ok hg) (schurModule_joint q ok hg h)

/-- The two factors corresponding to one diagram, as a module over the tensor product. -/
def schurSpecht (μ : Shapes dN n) : FDRep k (A ⊗[k] H) :=
  (schurModule q ok hg μ).external (spechtRep q hg μ.1)

theorem schurSpecht_simple_pairwise (h : ∀ d : ℕ, 0 < d → (q:k) ^ d ≠ 1) :
    (∀ μ : Shapes dN n, IsIrreducibleRep (schurSpecht q ok hg μ).ρ) ∧
      Pairwise fun μ ν : Shapes dN n => IsEmpty (schurSpecht q ok hg μ ≅ schurSpecht q ok hg ν) := by
  have := schurModule_nontrivial (m := m) (n := n) q ok hg
  have hs (μ : Shapes dN n) := spechtRep_nontrivial q hg μ.1
  exact FDRep.external_of_joint (V := schurModule q ok hg)
    (W := fun μ : Shapes dN n => spechtRep q hg μ.1)
    (schurModule_joint q ok hg h) (fun μ => spechtRep_surjective q hg μ.1)

variable (m n)

/-- The joint representation on the tensor power. -/
def jointAction : A ⊗[k] H →ₐ[k] Module.End k (⨂[k]^n (Fin dN → k)) :=
  Algebra.TensorProduct.lift π σ (hecke_gl_commute q m n ok)

/-- A direct sum decomposition intertwining both actions. -/
theorem schurWeyl_decomposition :
    ∃ e : (⨂[k]^n (Fin dN → k)) ≃ₗ[k] ⨁ μ : Shapes dN n, (schurSpecht q ok hg μ).V,
      ∀ x v μ, e (jointAction q m n ok x v) μ = (schurSpecht q ok hg μ).ρ x (e v μ) := by
  refine ⟨schurWeylSplit q hg dN n, fun x v μ => ?_⟩
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, map_add, DirectSum.add_apply, hx, hy, map_add,
      LinearMap.add_apply]
  | tmul x r =>
    rw [jointAction, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply]
    have e : σ r = squareAction q dN n ((jimboEquiv q n).symm r) := by
      simp [squareAction]
    rw [e]
    exact schurWeylSplit_apply q hg (commute_squareAction q m n ok x) ((jimboEquiv q n).symm r) v μ

end CatLib.QuantumGroup.GL
