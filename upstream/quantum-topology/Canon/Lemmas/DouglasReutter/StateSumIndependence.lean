/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.DouglasReutter.Invariant
public import Canon.Lemmas.Bicategory.SimpleClassCount
public import Canon.Lemmas.CraneYetter.TraceDual

@[expose] public section
/-! # The state sum of Douglas and Reutter does not depend on the bases, and is finite -/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex CraneYetter
open Function (update)
open scoped Classical

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}

omit [IsAlgClosed k] in
include h in
/-- A simplicial skeleton of a prefusion 2-category has finitely many objects. -/
theorem Skeleton.finite_obj (ω : Skeleton M) : ω.obj.Finite := by
  have := h.finite_simple
  let f : Quot (fun X Y : {X : B // IsSimple X} => Nonempty (Bicategory.Equivalence X.1 Y.1)) → B :=
    Quot.lift (fun X => (ω.existsUnique_obj X.1 X.2).choose) fun X Y hXY => by
      obtain ⟨⟨hm, hY⟩, -⟩ := (ω.existsUnique_obj Y.1 Y.2).choose_spec
      exact ((ω.existsUnique_obj X.1 X.2).choose_spec.2 _
        ⟨hm, nonempty_equivalence_trans hXY hY⟩).symm
  refine (Set.finite_range f).subset fun Y hY => ⟨Quot.mk _ ⟨Y, ω.isSimple_of_mem hY⟩, ?_⟩
  exact ((ω.existsUnique_obj Y (ω.isSimple_of_mem hY)).choose_spec.2 Y
    ⟨hY, ⟨Bicategory.Equivalence.id Y⟩⟩).symm

omit [IsAlgClosed k] in
include h in
/-- A simplicial skeleton of a prefusion 2-category has finitely many 1-morphisms between any
three objects. -/
theorem Skeleton.finite_hom (ω : Skeleton M) (A X Y : B) : (ω.hom A X Y).Finite := by
  by_cases hne : (ω.hom A X Y).Nonempty
  · obtain ⟨f₀, hf₀⟩ := hne
    obtain ⟨hA, hX, hY⟩ := ω.mem_obj_of_mem_hom hf₀
    have := (h.isFiniteSemisimpleCategory (M.tensorObj A X) Y).finite_simpleClasses
    let g : {x : Quotient (isIsomorphicSetoid (M.tensorObj A X ⟶ Y)) // Simple x.out} →
        (M.tensorObj A X ⟶ Y) := fun x => (ω.existsUnique_hom x.1.out hA hX hY x.2).choose
    refine (Set.finite_range g).subset fun f hf => ?_
    have := ω.simple_of_mem hf
    obtain ⟨i⟩ : Nonempty ((⟦f⟧ : Quotient (isIsomorphicSetoid _)).out ≅ f) :=
      Quotient.mk_out (s := isIsomorphicSetoid _) f
    exact ⟨⟨⟦f⟧, Simple.of_iso i⟩,
      ((ω.existsUnique_hom _ hA hX hY (Simple.of_iso i)).choose_spec.2 f ⟨hf, ⟨i⟩⟩).symm⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact Set.finite_empty

omit [IsAlgClosed k] in
include h in
/-- Finitely many states of a complex on finitely many vertices have values in a simplicial
skeleton of a prefusion 2-category. -/
theorem finite_isIn {V : Type*} [LinearOrder V] [Finite V] {K : PreAbstractSimplicialComplex V}
    (ω : Skeleton M) : Finite {Γ : State M K // Γ.IsIn ω} := by
  have : Finite K.OrdEdge := Finite.of_injective Subtype.val Subtype.val_injective
  have := finite_ordTriangle_of_finite K
  have := (ω.finite_obj h).to_subtype
  have := fun A X Y => (ω.finite_hom h A X Y).to_subtype
  refine Finite.of_injective (β := Σ o : K.OrdEdge → ω.obj,
    ∀ t : K.OrdTriangle, ω.hom (o t.edge2).1 (o t.edge0).1 (o t.edge1).1)
    (fun Γ => ⟨fun a => ⟨Γ.1.obj a, Γ.2.1 a⟩, fun t => ⟨Γ.1.hom t, Γ.2.2 t⟩⟩) ?_
  rintro ⟨⟨o₁, m₁, s₁, s₁'⟩, i₁⟩ ⟨⟨o₂, m₂, s₂, s₂'⟩, i₂⟩ he
  simp only [Sigma.mk.injEq] at he
  obtain rfl : o₁ = o₂ := funext fun a => congrArg Subtype.val (congrFun he.1 a)
  obtain rfl : m₁ = m₂ := funext fun t => congrArg Subtype.val (congrFun (eq_of_heq he.2) t)
  rfl

end DouglasReutter
