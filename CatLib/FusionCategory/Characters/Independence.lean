/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:49:24 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Action
public import CatLib.FusionCategory.Characters.Additivity
public import CatLib.TensorCategory.ChevalleyCriterion

/-! # Linear independence of internal characters -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
variable (p : PivotalStructure C)

/-- Internal character of X on the adjoint algebra. -/
def internalCharacter (X : C) : (I.obj (𝟙_ C)).1 ⟶ 𝟙_ C :=
  transfer p X (I.obj (𝟙_ C)) (a.counit.app _)

/-- Evaluate a character at a generalized element by currying the action. -/
theorem character_comp {T : C} (f : T ⟶ (I.obj (𝟙_ C)).1) (X : C) :
    f ≫ internalCharacter k a p X =
    tensorRightHomEquiv T X (Xᘁ) X (f ▷ X ≫ adjointAction k a X) ≫ pivotalCap p X := by
  unfold internalCharacter transfer
  rw [← closeStrand_precomp]
  let g := f ▷ X ≫ adjointAction k a X
  change closeStrand _ _ g = ((ρ_ T).inv ≫ T ◁ η_ X (Xᘁ) ≫
    (α_ T X (Xᘁ : C)).inv ≫ g ▷ (Xᘁ : C)) ≫ _
  unfold closeStrand
  monoidal

variable (split : IsSplit k C)
include split

/-- A projective probe can separate one irreducible character from all the others. -/
theorem character_probe (i : SimpleClass C) :
    ∃ (T : C) (f : T ⟶ (I.obj (𝟙_ C)).1),
      f ≫ internalCharacter k a p i.rep ≠ 0 ∧
      ∀ j : SimpleClass C, j ≠ i → f ≫ internalCharacter k a p j.rep = 0 := by
  classical
  let X := i.rep
  let := simple_rightDual_of_simple k X
  let := RingCategory.simpleUnit (C := C) k
  let := (coevaluation_mono_evaluation_epi (Xᘁ) ((Xᘁ)ᘁ) (id_nonzero _)).2
  obtain ⟨Q⟩ := EnoughProjectives.presentation (X ⊗ (Xᘁ : C))
  let := Q.projective
  let := Q.epi
  let v : ∀ j : SimpleClass C, Q.p ⟶ j.rep ⊗ (j.repᘁ : C) :=
    Function.update (fun _ => 0) i Q.f
  let e (j : SimpleClass C) := tensorRightHomEquiv Q.p j.rep (j.repᘁ) j.rep
  obtain ⟨f,hf⟩ := exists_action k a (SimpleProjectiveCovers.choose k C) split Q.p
    (fun j => (e j).symm (v j))
  have eq (j : SimpleClass C) :
      f ≫ internalCharacter k a p j.rep = v j ≫ pivotalCap p j.rep := by
    rw [character_comp, hf, (e j).apply_symm_apply]
  refine ⟨Q.p,f,?_,fun j hj => ?_⟩
  · rw [eq, show v i = Q.f from Function.update_self ..]
    have : Epi (pivotalCap p X) := by unfold pivotalCap; infer_instance
    intro he
    apply id_nonzero (𝟙_ C)
    apply (cancel_epi (Q.f ≫ pivotalCap p X)).mp
    rw [comp_id, he, comp_zero]
  · rw [eq, show v j = 0 from Function.update_of_ne hj _ _, zero_comp]

/-- Shimizu, Theorem 4.1, over any splitting field. -/
theorem internalCharacter_linearIndependent :
    LinearIndependent k (fun i : SimpleClass C => internalCharacter k a p i.rep) := by
  apply linearIndependent_iff'.mpr
  intro s c hc i hi
  obtain ⟨T,f,hn,hz⟩ := character_probe k a p split i
  have h := congrArg (f ≫ ·) hc
  simp only [Preadditive.comp_sum, Linear.comp_smul, comp_zero] at h
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by rw [hz j hj, smul_zero])] at h
  exact (smul_eq_zero.mp h).resolve_right hn

end CatLib.FusionCenter
