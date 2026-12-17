/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:09:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FreePoints

/-! # Finiteness of free terms in the second resolution

Use generators on simple columns on both sides and a basis of a finite
Hom space between them. Every point of the free bimodule lies in their
span over the enveloping ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory Limits Hochschild
open scoped IndTensor TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C] (X V U : C)
local notation "B" => total X
local notation "R" => InvariantAlgebra X
local notation "J" => Ind.yoneda (C := C)
local notation "P" => freeBimod (total X) (Ind.yoneda.obj V)
local notation "E" => enveloping X
local notation "M" => multiplicity X (freeBimod (total X) (Ind.yoneda.obj V)) U

theorem wrap_smul {A D : C} (a : ℂ) (v : U ⟶ (A ⊗ V) ⊗ D)
    (x : (J).obj A ⟶ B) (y : (J).obj D ⟶ B) :
    wrap X V (a • v) x y =
      wrap X V v x y ≫ (outer X P (a • (1 : E))).asHom := by
  have h : outer X P 1 = 1 := (outer X P).toRingHom.map_one'
  rw [map_smul, h, wrap, Functor.map_smul,
    Linear.smul_comp]
  change _ = wrap X V v x y ≫ (a • 𝟙 (P).X)
  rw [Linear.comp_smul, Category.comp_id]
  rfl

/-- Reduction from arbitrary points to the chosen simple generators
in each outer slot. -/
theorem span_free {n : SimpleClass C → ℕ}
    (s : ∀ i : SimpleClass C, Fin (n i) → ColumnModule X i.rep)
    (hs : ∀ i, Submodule.span R (Set.range (s i)) = ⊤)
    (L : Submodule E M)
    (gen : ∀ (i j : SimpleClass C) (a : Fin (n i)) (b : Fin (n j))
      (v : U ⟶ (i.rep ⊗ V) ⊗ j.rep),
        wrap X V v (columnsEquiv X _ (s i a)) (columnsEquiv X _ (s j b)) ∈ L) :
    L = ⊤ := by
  apply top_unique
  intro f _
  obtain ⟨A,D,v,x,y,rfl⟩ := exists_wrap X V (U := U) f
  let Q := fun (A : C) (x : (J).obj A ⟶ B) => ∀ (D : C) (y : (J).obj D ⟶ B)
    (v : U ⟶ (A ⊗ V) ⊗ D), wrap X V v x y ∈ L
  suffices h : ∀ A x, Q A x from h A x D y v
  apply column_induction X s hs
  · intro A D y v
    have h := wrap_add_left X V v (0 : (J).obj A ⟶ B) y 0
    rw [zero_add] at h
    rw [show wrap X V v (0 : (J).obj A ⟶ B) y = 0 from (add_left_cancel
        ((add_zero _).trans h)).symm]
    exact L.zero_mem
  · intro A x x' hx hx' D y v
    rw [wrap_add_left]
    exact L.add_mem (hx D y v) (hx' D y v)
  · intro A A' a x hx D y v
    rw [wrap_pre_left]
    exact hx _ _ _
  · intro A r x hx D y v
    rw [wrap_left]
    exact L.smul_mem (r ⊗ₜ[ℂ] (1 : R)) (hx D y v)
  · intro i a
    let x := columnsEquiv X _ (s i a)
    let Q' := fun (D : C) (y : (J).obj D ⟶ B) =>
      ∀ v : U ⟶ (i.rep ⊗ V) ⊗ D, wrap X V v x y ∈ L
    apply column_induction X s hs Q'
    · intro D v
      have h := wrap_add_right X V v x (0 : (J).obj D ⟶ B) 0
      rw [zero_add] at h
      rw [show wrap X V v x (0 : (J).obj D ⟶ B) = 0 from (add_left_cancel
          ((add_zero _).trans h)).symm]
      exact L.zero_mem
    · intro D y y' hy hy' v
      rw [wrap_add_right]
      exact L.add_mem (hy v) (hy' v)
    · intro D D' b y hy v
      rw [wrap_pre_right]
      exact hy _
    · intro D r y hy v
      rw [wrap_right]
      exact L.smul_mem ((1 : R) ⊗ₜ[ℂ] r) (hy v)
    · exact fun j b => gen i j a b

/-- The multiplicity module of a free term with finite middle object
is finite over R ⊗ℂ R. -/
theorem free_finite : Module.Finite E M := by
  classical
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  have col (i : SimpleClass C) : ∃ (n : ℕ) (s : Fin n → ColumnModule X i.rep),
      Submodule.span R (Set.range s) = ⊤ := by
    let := finite_columns_complex X i.rep
    exact Module.Finite.exists_fin
  choose n s hs using col
  have mid (i j : SimpleClass C) :
      ∃ (m : ℕ) (t : Fin m → (U ⟶ (i.rep ⊗ V) ⊗ j.rep)),
        Submodule.span ℂ (Set.range t) = ⊤ := Module.Finite.exists_fin
  choose m t ht using mid
  let I := Σ i j : SimpleClass C, Fin (n i) × Fin (n j) × Fin (m i j)
  let gen : I → M := fun ⟨i,j,a,b,c⟩ =>
    wrap X V (t i j c) (columnsEquiv X _ (s i a)) (columnsEquiv X _ (s j b))
  let L := Submodule.span E (Set.range gen)
  refine ⟨Submodule.fg_def.mpr ⟨_, Set.finite_range gen, ?_⟩⟩
  apply span_free X V U s hs
  intro i j a b v
  have hv : v ∈ Submodule.span ℂ (Set.range (t i j)) := by rw [ht]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨c,rfl⟩ := hw
    exact Submodule.subset_span (s := Set.range gen) ⟨⟨i,j,a,b,c⟩, rfl⟩
  | zero =>
    rw [wrap, Functor.map_zero, zero_comp]
    exact L.zero_mem
  | add w w' _ _ hw hw' =>
    rw [wrap, Functor.map_add, Preadditive.add_comp]
    exact L.add_mem hw hw'
  | smul r w _ hw =>
    rw [wrap_smul]
    exact L.smul_mem (r • (1 : E)) hw

theorem free_finiteBimod : FiniteBimod X P :=
  fun i => free_finite X V i.rep

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
