/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:29:33 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.SphericalQuotient
public import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # Resolving tensor words in a trace quotient

Given candidate simple objects `S i` and generating objects `G j`, it suffices
to resolve the tensor unit and each `S i ⊗ G j` through the `S i`, modulo the
trace radical. In the quotient, appending a letter and substituting these
local resolutions gives a resolution for an arbitrary tensor word. Passing
to sums and retracts does not require an abelian source.

This abstracts the tensor-word argument in `CatLib.VerlindeTwo.Resolution`.
The generator products may have multiplicities and arbitrary negligible
complements, as in Wenzl's construction of fusion categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

section Additive
variable {I : Type*} {C : Type*} [Category* C] [Preadditive C]

/-- An identity resolution `∑ j, p j ≫ q j = 𝟙 X` through objects in the
family `S`. Indices may repeat, and the empty sum is allowed. -/
def Resolves (S : I → C) (X : C) : Prop :=
  ∃ (n : ℕ) (a : Fin n → I) (p : ∀ j, X ⟶ S (a j)) (q : ∀ j, S (a j) ⟶ X),
    ∑ j, p j ≫ q j = 𝟙 X

namespace Resolves
variable {S : I → C} {X Y : C}

/-- A resolution indexed by any finite type can be reindexed by `Fin n`. -/
theorem of_fintype {A : Type*} [Fintype A] (a : A → I)
    (p : ∀ j, X ⟶ S (a j)) (q : ∀ j, S (a j) ⟶ X)
    (h : ∑ j, p j ≫ q j = 𝟙 X) : Resolves S X := by
  let b := (Fintype.equivFin A).symm
  exact ⟨_, a ∘ b, fun j => p (b j), fun j => q (b j),
    (b.sum_comp fun i => p i ≫ q i).trans h⟩

/-- The chosen summand `S i` has a one-term resolution. -/
theorem single (S : I → C) (i : I) : Resolves S (S i) :=
  of_fintype (fun _ : Unit => i) (fun _ => 𝟙 _) (fun _ => 𝟙 _) (by simp)

/-- Compose all projections and inclusions with a retraction. -/
theorem of_retract (h : Resolves S Y) (r : Retract X Y) : Resolves S X := by
  obtain ⟨n,a,p,q,eq⟩ := h
  refine ⟨n,a,fun i => r.i ≫ p i, fun i => q i ≫ r.r, ?_⟩
  simp only [Category.assoc, ← Preadditive.comp_sum]
  simp_rw [← Category.assoc (p _) (q _) r.r]
  rw [← Preadditive.sum_comp, eq, Category.id_comp, r.retract]

/-- Every additive functor sends a resolution to the image resolution. -/
theorem map {D : Type*} [Category* D] [Preadditive D] (h : Resolves S X)
    (F : C ⥤ D) [F.Additive] : Resolves (F.obj ∘ S) (F.obj X) := by
  obtain ⟨n,a,p,q,eq⟩ := h
  refine ⟨n,a,fun i => F.map (p i), fun i => F.map (q i), ?_⟩
  rw [← F.map_id, ← eq, F.map_sum]
  simp only [F.map_comp]

/-- Resolving each intermediate summand flattens the two resolutions
to a single one indexed by the dependent sum of their index types. -/
theorem trans {B : Type*} {T : B → C} (h : Resolves T X)
    (step : ∀ b, Resolves S (T b)) : Resolves S X := by
  obtain ⟨n,a,p,q,eq⟩ := h
  choose m b u v hm using fun i => step (a i)
  refine of_fintype (fun j : Σ i, Fin (m i) => b j.1 j.2)
    (fun j => p j.1 ≫ u j.1 j.2) (fun j => v j.1 j.2 ≫ q j.1) ?_
  rw [Fintype.sum_sigma, ← eq]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Category.assoc, ← Preadditive.comp_sum]
  simp_rw [← Category.assoc (u i _) (v i _) (q i)]
  rw [← Preadditive.sum_comp, hm, Category.id_comp]

/-- The projections and inclusions of a biproduct resolve its identity. -/
theorem biproduct {A : Type*} [Fintype A] (a : A → I) [HasBiproduct fun i => S (a i)] :
    Resolves S (⨁ fun i => S (a i)) :=
  of_fintype a (biproduct.π _) (biproduct.ι _) biproduct.total

/-- An object retracting from a finite sum of members of `S` has a resolution. -/
theorem of_sum_retract {A : Type*} [Fintype A] (a : A → I) [HasBiproduct fun i => S (a i)]
    (r : Retract X (⨁ fun i => S (a i))) : Resolves S X :=
  (biproduct a).of_retract r

end Resolves
end Additive

section Words
variable {I J : Type*} {C : Type*} [Category* C] [MonoidalCategory C]

/-- The left-associated word obtained by appending letters `G j` to the unit. -/
def generatorWord (G : J → C) (w : List J) : C :=
  w.foldl (fun X j => X ⊗ G j) (𝟙_ C)

variable [Preadditive C] [MonoidalPreadditive C] {S : I → C} {G : J → C} {X : C}

/-- Appending one letter reduces to the products of the individual summands
with that letter, by functoriality of `- ⊗ Y`. -/
theorem Resolves.tensorRight (h : Resolves S X) (Y : C)
    (step : ∀ i, Resolves S (S i ⊗ Y)) : Resolves S (X ⊗ Y) :=
  (h.map (MonoidalCategory.tensorRight Y)).trans step

/-- Induction on letters with no multiplicity-free assumption. -/
theorem Resolves.word (unit : Resolves S (𝟙_ C))
    (step : ∀ i j, Resolves S (S i ⊗ G j)) (w : List J) :
    Resolves S (generatorWord G w) := by
  suffices ∀ X : C, Resolves S X → Resolves S (w.foldl (fun Y j => Y ⊗ G j) X) from
    this _ unit
  induction w with
  | nil => exact fun _ h => h
  | cons j w ih => exact fun _ h => ih _ (h.tensorRight _ fun i => step i j)

end Words

namespace CyclicTrace
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {V : Type*} [AddCommGroup V] [Module k V] (t : CyclicTrace k C V)
    {I J : Type*} (S : I → C)

/-- A sum of factorizations differing from the identity by a negligible
morphism becomes a resolution after projection. -/
theorem resolves_of_radical {X : C} {A : Type*} [Fintype A] (a : A → I)
    (p : ∀ j, X ⟶ S (a j)) (q : ∀ j, S (a j) ⟶ X)
    (h : 𝟙 X - ∑ j, p j ≫ q j ∈ t.radical X X) :
    Resolves (t.project.obj ∘ S) (t.project.obj X) := by
  have eq := (t.map_zero_iff _).mpr h
  rw [t.project.map_sub, sub_eq_zero, t.project.map_id, t.project.map_sum] at eq
  exact Resolves.of_fintype a (fun j => t.project.map (p j)) (fun j => t.project.map (q j))
    (by simpa only [t.project.map_comp] using eq.symm)

/-- A negligible complement to a sum of candidate simples contributes zero
to the projected identity. Vanishing is required for every endomorphism of `Z`. -/
theorem resolves_of_split {X Z : C} {A : Type*} [Fintype A] (a : A → I)
    [HasBiproduct fun i => S (a i)] [HasBinaryBiproduct (⨁ fun i => S (a i)) Z]
    (e : X ≅ (⨁ fun i => S (a i)) ⊞ Z) (hz : ∀ f, t.tr Z f = 0) :
    Resolves (t.project.obj ∘ S) (t.project.obj X) := by
  have z : IsZero (t.project.obj Z) := by
    rw [IsZero.iff_id_eq_zero, ← t.project.map_id, t.map_zero_iff]
    exact fun _ => hz _
  refine ((Resolves.biproduct (S := S) a).map t.project).of_retract
    ⟨t.project.map (e.hom ≫ biprod.fst), t.project.map (biprod.inl ≫ e.inv), ?_⟩
  have total : (e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv) +
      (e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv) = 𝟙 X := by
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, ← Category.assoc,
      ← Category.assoc biprod.snd, ← Preadditive.add_comp, biprod.total,
      Category.id_comp, Iso.hom_inv_id]
  rw [← t.project.map_id, ← total, t.project.map_add,
    t.project.map_comp (e.hom ≫ biprod.fst),
    t.project.map_comp (e.hom ≫ biprod.snd),
    z.eq_zero_of_src (t.project.map (biprod.inr ≫ e.inv)), comp_zero, add_zero]

variable [MonoidalCategory C] [MonoidalPreadditive C]
    [TensorStable t.relation] (G : J → C)

/-- Word generation up to sums and retracts in the source, together with
local resolutions in the quotient, resolves every projected object. -/
theorem resolves_of_words (unit : Resolves (t.project.obj ∘ S) (t.project.obj (𝟙_ C)))
    (step : ∀ i j, Resolves (t.project.obj ∘ S) (t.project.obj (S i ⊗ G j)))
    {X : C} (gen : Resolves (generatorWord G) X) :
    Resolves (t.project.obj ∘ S) (t.project.obj X) := by
  apply (gen.map t.project).trans
  intro w
  have eq : t.project.obj (generatorWord G w) = generatorWord (t.project.obj ∘ G) w := by
    unfold generatorWord
    suffices ∀ Y : C, t.project.obj (w.foldl (fun Z j => Z ⊗ G j) Y) =
        w.foldl (fun Z j => Z ⊗ t.project.obj (G j)) (t.project.obj Y) from this _
    induction w with
    | nil => exact fun _ => rfl
    | cons j w ih => exact fun Y => ih (Y ⊗ G j)
  rw [Function.comp_apply, eq]
  exact Resolves.word unit step w

/-- The projected `S i` are orthogonal Schur generators. The tensor step
only ranges over pairs of a candidate simple and a generator. -/
def schurGeneratorsOfWords
    (survive : ∀ i, t.tr (S i) (𝟙 _) ≠ 0)
    (scalars : ∀ i, Function.Surjective (algebraMap k (End (S i))))
    (orthogonal : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f ∈ t.radical _ _)
    (unit : Resolves (t.project.obj ∘ S) (t.project.obj (𝟙_ C)))
    (step : ∀ i j, Resolves (t.project.obj ∘ S) (t.project.obj (S i ⊗ G j)))
    (gen : ∀ X, Resolves (generatorWord G) X) : SchurGenerators k I t.Quot where
  obj i := t.project.obj (S i)
  scalars i := by
    have : Nontrivial (End (t.project.obj (S i))) := by
      refine nontrivial_of_ne 1 0 fun e => survive i ?_
      have z : t.project.map (𝟙 (S i)) = 0 := by rw [t.project.map_id]; exact congrArg End.asHom e
      simpa using ((t.map_zero_iff _).mp z) (𝟙 _)
    refine ⟨(algebraMap k _).injective, fun f => ?_⟩
    obtain ⟨g,hg⟩ := t.project.map_surjective f.asHom
    obtain ⟨a,ha⟩ := scalars i (End.of g)
    exact ⟨a, End.ext ((congrArg t.project.map (congrArg End.asHom ha)).trans hg)⟩
  orthogonal {i j} ne f := by
    obtain ⟨f,rfl⟩ := t.project.map_surjective f
    exact (t.map_zero_iff _).mpr (orthogonal i j ne f)
  generate X := t.resolves_of_words S G unit step (gen X.as)

end CyclicTrace
end CatLib
end
