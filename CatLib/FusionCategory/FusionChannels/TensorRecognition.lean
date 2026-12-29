/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:28:53 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.BraidedRecognition
public import CatLib.TensorCategory.Semisimple.GradingCharacter
public import CatLib.FusionCategory.Finiteness.Pivotal
public import CatLib.TensorCategory.Pivotal.Cover.Universal

/-! # Tensor recognition by recoupling and uniqueness of a pivot -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalPreadditive
open Category Limits
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open ChannelComparison ChannelComparison.Labels FusionCenter

variable {k : Type} [Field k] [IsAlgClosed k]

/-- Equality of F-symbols alone gives a linear monoidal equivalence. -/
theorem ChannelComparison.Basis.tensorRecognition {I : Type} [Fintype I]
    {C D : Type*} [Category.{0} C] [FusionCategory k C] [Category.{0} D] [FusionCategory k D]
    {V : I → C} {W : I → D} {N : I → I → I → Bool}
    (P : Basis N V) (Q : Basis N W) (v : Labels V) (w : Labels W)
    (u : I) (s : V u ≅ 𝟙_ C) (t : W u ≅ 𝟙_ D)
    {A : I → I → I → I → I → I → k} (p : P.Recouples A) (q : Q.Recouples A) :
    ∃ e : C ≌ D, e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  obtain ⟨E,lin,⟨f⟩⟩ := v.equivalence (k := k) w
  let F := E.functor
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  let : F.Linear k := lin
  obtain ⟨η,b⟩ := P.tensorator Q F f v
  let c := coreMonoidalOfAssociativity F (t.symm ≪≫ f u ≪≫ F.mapIso s)
    (fun X Y => (η.app X).app Y) (natural F η)
    (v.association F η (P.associate Q F f η b p q))
  exact ⟨E,lin,⟨c.toMonoidal⟩⟩

open TensorIdentityAut

/-- It suffices to show that the characters on the simple objects are trivial. -/
theorem subsingleton_pivotal_of_simple_scalars (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]
    (h : ∀ (s : TensorIdentityAut C) (i : SimpleClass C), s.simpleScalar k i = 1) :
    Subsingleton (PivotalStructure C) := by
  have ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  have trivial (s : TensorIdentityAut C) : s = 1 := by
    apply (characterEquiv k ss).injective
    rw [map_one]
    apply MonoidHom.ext
    intro g
    obtain ⟨i,rfl⟩ := semisimpleUniversalGrading_faithful k ss g
    change s.character k ss _ = 1
    rw [character_degree,h]
  constructor
  intro p q
  exact p.parameterize.symm.injective ((trivial _).trans (trivial _).symm)

/-- If every simple occurs in its own tensor square, the grading relation
forces the ratio of two pivots to be the trivial character. -/
theorem subsingleton_pivotal_of_squares (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]
    (h : ∀ i : SimpleClass C, ∃ f : i.rep ⟶ i.rep ⊗ i.rep, f ≠ 0) :
    Subsingleton (PivotalStructure C) := by
  apply subsingleton_pivotal_of_simple_scalars k
  intro s i
  obtain ⟨f,hf⟩ := h i
  exact mul_left_cancel ((s.simpleScalar_tensor k i i i hf).symm.trans (mul_one _).symm)

/-- If a single simple tensor square contains every simple object, all
simple scalars are equal, and therefore the pivot is unique if it exists. -/
theorem subsingleton_pivotal_of_full_square (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] (j : SimpleClass C)
    (h : ∀ i : SimpleClass C, ∃ f : i.rep ⟶ j.rep ⊗ j.rep, f ≠ 0) :
    Subsingleton (PivotalStructure C) := by
  apply subsingleton_pivotal_of_simple_scalars k
  intro s i
  have eq (l : SimpleClass C) : s.simpleScalar k l = s.simpleScalar k j * s.simpleScalar k j := by
    obtain ⟨_,hf⟩ := h l
    exact s.simpleScalar_tensor k j j l hf
  have one : s.simpleScalar k j = 1 := mul_left_cancel ((eq j).symm.trans (mul_one _).symm)
  rw [eq i,one,one_mul]

/-- A linear tensor equivalence identifying the two pivotal structures. -/
def PivotallyEquivalent (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (p : PivotalStructure C) (q : PivotalStructure D) : Prop :=
  ∃ e : C ≌ D, e.functor.Linear k ∧ ∃ _ : e.functor.Monoidal, PivotalPair.Preserves e.functor p q

theorem pivotallyEquivalent_of_unique {k : Type*} [Field k] {C D : Type*}
    [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    (p : PivotalStructure C) (q : PivotalStructure D) [Subsingleton (PivotalStructure C)]
    (e : C ≌ D) (lin : e.functor.Linear k) [e.functor.Monoidal] :
    PivotallyEquivalent k p q := by
  refine ⟨e,lin,inferInstance,?_⟩
  rw [Subsingleton.elim p (q.restrict e.functor)]
  exact q.restrict_component e.functor

end CatLib
