/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:33:19 +08:00
-/
module

public import CatLib.BraidGroup.Hecke.TensorShapes
public import CatLib.HopfAlgebra.Quantum.SchurWeyl.DoubleCentralizer

/-! # The Hecke blocks in the Jimbo representation

The square parameter normalization identifies Jimbo's action with the
Hecke operators on words. The multiplicity spaces of precisely the
diagrams with at most N rows have a nonzero vector of the diagram's weight.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchurWeyl
open HeckeAlgebra HeckeAlgebra.Seminormal HeckeAlgebra.WordOperators QuantumGroup
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 155000

/-- Young diagrams of size n with at most N rows. -/
abbrev Shapes (N n : ℕ) := {μ : YD n // μ.1.colLen 0 ≤ N}

variable {k : Type*} [Field k] (q : kˣ) (N n : ℕ)
local notation "t" => ((q:k) * q)
local notation "A" => HeckeAlgebra k (t - 1) t n

/-- The Hecke action in the square parameter normalization. -/
def squareAction : A →ₐ[k] Module.End k (⨂[k]^n (Fin N → k)) :=
  (jimboHecke q N n).comp (jimboEquiv q n).toAlgHom

theorem toWords_squareAction (x : A) :
    toWords k N n (squareAction q N n x) =
      WordOperators.rep t (q:k) (fun _ => t) rfl (fun _ => Or.inl rfl) n x := by
  have h : (toWords k N n).toAlgHom.comp (squareAction q N n) =
      WordOperators.rep t (q:k) (fun _ => t) rfl (fun _ => Or.inl rfl) n := by
    refine algHom_ext _ _ fun i => ?_
    change toWords k N n (jimboHecke q N n (jimboEquiv q n _)) = _
    rw [jimboEquiv_T, map_smul, jimboHecke_T, map_smul, jimboOperator,
      conj_adjacentOperator, exchange, smul_smul, mul_inv_cancel₀ q.ne_zero, one_smul,
      WordOperators.rep_T]
  exact DFunLike.congr_fun h x

variable {N n}
local instance : Fintype (Shapes N n) := Fintype.ofFinite _
variable (hg : IsGeneric ((q : k) * q))

/-- The family of Specht modules that occurs in tensor space. -/
abbrev factors (N n : ℕ) (μ : Shapes N n) := Specht hg μ.1

theorem factors_surjective (N n : ℕ) :
    Function.Surjective (SimpleFamily.action k (HeckeAlgebra k (t - 1) t n) (factors q hg N n)) := by
  intro g
  obtain ⟨x, hx⟩ := Specht.action_surjective hg n fun η =>
    if h : η.1.colLen 0 ≤ N then g ⟨η, h⟩ else 0
  refine ⟨x, funext fun μ => ?_⟩
  have h := congrFun hx μ.1
  rw [dite_eq_left μ.2] at h
  exact h

/-- Exactly the blocks retained by the row bound detect the action. -/
theorem squareAction_eq_zero_iff (x : A) :
    squareAction q N n x = 0 ↔ SimpleFamily.action k A (factors q hg N n) x = 0 := by
  rw [← (map_eq_zero_iff _ (toWords k N n).injective), toWords_squareAction,
    rep_eq_zero_iff_specht hg _ rfl]
  exact ⟨fun h => funext fun μ => h μ.1 μ.2, fun h μ hμ => congrFun h ⟨μ, hμ⟩⟩

/-- Choose a tableau in the given block detected by a word of the diagram's weight. -/
def rowTableau (μ : Shapes N n) : Std μ.1.1.cells n :=
  (exists_row_word hg (q:k) rfl μ.1 μ.2).choose

/-- The multiplicity space of the Specht module labelled by μ. -/
abbrev schurSpace (μ : Shapes N n) : Submodule k (⨂[k]^n (Fin N → k)) :=
  SimpleFamily.multSpace
    (V := factors q hg N n) (κ := fun ν => Std ν.1.1.cells n)
    (fun ν => Specht.basis hg ν.1) (factors_surjective q hg N n)
    (squareAction q N n) (rowTableau q hg) μ

theorem exists_weight_vector (μ : Shapes N n) :
    ∃ (f : Fin n → Fin N) (x : A), (∀ a, letterCount f a = μ.1.1.rowLen a) ∧
      squareAction q N n x ((wordEquiv k N n).symm (bas f)) ∈ schurSpace q hg μ ∧
      squareAction q N n x ((wordEquiv k N n).symm (bas f)) ≠ 0 := by
  let v := rowTableau q hg μ
  let x := SimpleFamily.unit
    (V := factors q hg N n) (κ := fun ν => Std ν.1.1.cells n)
    (fun ν => Specht.basis hg ν.1) (factors_surjective q hg N n) μ v v
  obtain ⟨f, hf, hv⟩ := (exists_row_word hg (q:k) rfl μ.1 μ.2).choose_spec
  refine ⟨f, x, hf, ⟨_, rfl⟩, fun hz => ?_⟩
  have h : yrep hg μ.1 x (Finsupp.single v 1) = 0 := hv x (by
    rw [← toWords_squareAction, toWords_bas, ← wordEquiv_symm_bas, hz, map_zero])
  let b := Specht.basis hg μ.1
  change SimpleFamily.action k A (factors q hg N n) x μ (b v) = 0 at h
  unfold x at h
  rw [SimpleFamily.action_unit, Pi.single_eq_same] at h
  change (b.coord v).smulRight (b v) (b v) = 0 at h
  apply b.ne_zero v
  simpa only [LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, one_smul] using h

theorem schurSpace_nontrivial (μ : Shapes N n) : Nontrivial (schurSpace q hg μ) := by
  obtain ⟨_, _, _, hm, hn⟩ := exists_weight_vector q hg μ
  exact ⟨⟨⟨_, hm⟩, 0, fun h => hn (congrArg Subtype.val h)⟩⟩

open scoped DirectSum

/-- Split the tensor power into the tensor products of the multiplicity
spaces and the Specht modules. -/
def schurWeylSplit (N n : ℕ) :
    (⨂[k]^n (Fin N → k)) ≃ₗ[k] ⨁ μ : Shapes N n, schurSpace q hg μ ⊗[k] factors q hg N n μ :=
  SimpleFamily.splitEquiv
    (V := factors q hg N n) (κ := fun ν => Std ν.1.1.cells n)
    (fun ν => Specht.basis hg ν.1) (factors_surjective q hg N n)
    (squareAction q N n) (fun x => (squareAction_eq_zero_iff (N := N) q hg x).mpr) (rowTableau q hg)

/-- The commuting action preserves each multiplicity space. -/
theorem mem_schurSpace_of_commute {x : Module.End k (⨂[k]^n (Fin N → k))}
    (hx : ∀ r, Commute x (squareAction q N n r)) (μ : Shapes N n)
    {y} (hy : y ∈ schurSpace q hg μ) : x y ∈ schurSpace q hg μ :=
  SimpleFamily.apply_mem_multSpace
    (V := factors q hg N n) (κ := fun ν => Std ν.1.1.cells n)
    (fun ν => Specht.basis hg ν.1) (factors_surjective q hg N n)
    (squareAction q N n) (rowTableau q hg) hx μ hy

/-- Tensor-product actions on the summands of the splitting. -/
theorem schurWeylSplit_apply {x : Module.End k (⨂[k]^n (Fin N → k))}
    (hx : ∀ r, Commute x (squareAction q N n r)) (r : A) (v : ⨂[k]^n (Fin N → k))
    (μ : Shapes N n) :
    schurWeylSplit q hg N n (x (squareAction q N n r v)) μ = TensorProduct.map
      (x.restrict fun _ hy => mem_schurSpace_of_commute q hg hx μ hy)
      (SimpleFamily.action k A (factors q hg N n) r μ)
      (schurWeylSplit q hg N n v μ) :=
  SimpleFamily.splitEquiv_apply_commute
    (V := factors q hg N n) (κ := fun ν => Std ν.1.1.cells n)
    (fun ν => Specht.basis hg ν.1)
    (factors_surjective q hg N n) (squareAction q N n)
    (fun y => (squareAction_eq_zero_iff (N := N) q hg y).mpr) (rowTableau q hg) hx r v μ

/-- Arbitrary simultaneous endomorphisms of the multiplicity spaces
extend to a map commuting with the action of the Hecke algebra. -/
theorem schurSpace_extend (ψ : ∀ μ : Shapes N n, Module.End k (schurSpace q hg μ)) :
    ∃ x : Module.End k (⨂[k]^n (Fin N → k)), (∀ r, Commute x (jimboHecke q N n r)) ∧
      ∀ μ (y : schurSpace q hg μ), x y = ψ μ y := by
  obtain ⟨x, hx, he⟩ := SimpleFamily.exists_commute_extend
    (V := factors q hg N n) (κ := fun ν => Std ν.1.1.cells n)
    (fun ν => Specht.basis hg ν.1)
    (factors_surjective q hg N n) (squareAction q N n)
    (fun y => (squareAction_eq_zero_iff (N := N) q hg y).mpr) (rowTableau q hg) ψ
  refine ⟨x, fun r => ?_, he⟩
  obtain ⟨y, rfl⟩ := (jimboEquiv q n).surjective r
  exact hx y

end CatLib.QuantumSchurWeyl
