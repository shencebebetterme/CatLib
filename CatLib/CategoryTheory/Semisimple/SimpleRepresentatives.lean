/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Representatives of the simple objects of a finite semisimple category over an algebraically
closed field.
-/
public import CatLib.CategoryTheory.Semisimple.EndSimple
public import CatLib.CategoryTheory.Linear.Semisimple
public import CatLib.CategoryTheory.Semisimple.Completeness

@[expose] public section
/-!
# Representatives of the simple objects

A finite semisimple category over an algebraically closed field has a finite Hom-orthogonal
family of non-zero objects with scalar endomorphisms of which every object is a finite direct
sum (`Linear.IsFiniteSemisimple.exists_homOrthogonal_family`).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Finite simple biproducts give orthogonal coordinates in CatLib's simple skeleton. -/
theorem _root_.CatLib.SimpleClass.nonempty_decomposition [CatLib.HasSimpleBiproducts C] (A : C) :
    Nonempty (Decomposition (@CatLib.SimpleClass.rep C _ _) A) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e₀⟩⟩ := CatLib.HasSimpleBiproducts.decompose A
  let e := e₀.symm
  let idx := fun i => @CatLib.SimpleClass.of C _ _ (S i) (hS i)
  let σ : ∀ i, (idx i).rep ≅ S i := fun i => @CatLib.SimpleClass.repOfIso C _ _ (S i) (hS i)
  refine ⟨{ n := n
            idx := idx
            ι := fun i => (σ i).hom ≫ b.ι i ≫ e.hom
            π := fun i => e.inv ≫ b.π i ≫ (σ i).inv
            ι_π := fun i => by simp
            ι_π_ne := fun i j h => by simp [reassoc_of% b.ι_π, dite_eq_right h]
            total := ?_ }⟩
  have key := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
  simpa [Preadditive.sum_comp, Preadditive.comp_sum] using key

/-- Resolution of the identity in the chosen simple representatives. -/
theorem _root_.CatLib.SimpleClass.exists_total [CatLib.HasSimpleBiproducts C] (X : C) :
    ∃ (m : ℕ) (a : Fin m → CatLib.SimpleClass C) (ι : ∀ i, (a i).rep ⟶ X)
      (π : ∀ i, X ⟶ (a i).rep), ∑ i, π i ≫ ι i = 𝟙 X := by
  obtain ⟨D⟩ := CatLib.SimpleClass.nonempty_decomposition X
  exact ⟨D.n, D.idx, D.ι, D.π, D.total⟩

/-- A finite semisimple category over an algebraically closed field has a finite Hom-orthogonal
family of non-zero objects with scalar endomorphisms, of which every object is a finite direct
sum. -/
theorem Linear.IsFiniteSemisimple.exists_homOrthogonal_family (k : Type w) [Field k]
    [IsAlgClosed k] [Linear k C] [Linear.IsFiniteSemisimple k C] :
    ∃ (I : Type u) (_ : Finite I) (X : I → C), HomOrthogonal X ∧ (∀ i, 𝟙 (X i) ≠ 0) ∧
      (∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) ∧
      ∀ A : C, Nonempty (Decomposition X A) := by
  refine ⟨CatLib.SimpleClass C,
    Linear.IsFiniteSemisimple.finite_simpleClasses k, CatLib.SimpleClass.rep, fun x y hxy => ?_,
    fun x => id_nonzero _, fun x f => ?_, fun A => ?_⟩
  · refine ⟨fun f g => ?_⟩
    have h : ∀ f : x.rep ⟶ y.rep, f = 0 := fun f => by
      by_contra hf
      have := CatLib.HasSchurDecomposition.isIso_of_ne_zero inferInstance inferInstance hf
      exact hxy (CatLib.SimpleClass.eq_of_iso (asIso f))
    rw [h f, h g]
  · exact (inferInstance : Linear.IsFiniteSemisimple k C).end_eq_smul_id f
  · exact CatLib.SimpleClass.nonempty_decomposition A

end CategoryTheory
