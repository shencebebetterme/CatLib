/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:58:59 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.FieldMonoidal
public import CatLib.CategoryTheory.Semisimple.FramedSemisimple
public import CatLib.CategoryTheory.Monoidal.Duality.PrescribedEvaluation
public import CatLib.TensorCategory.Semisimple.SemisimpleDuality

/-!
# Descending dualities without choosing more scalars

For a simple object and its dual, choose a nonzero cup and cap over the
smaller field. The unique normalization coefficient is already in that
field, since the unnormalized snake is an endomorphism of a simple
representative with a one-dimensional frame.
-/

@[expose] public section
noncomputable section
namespace CatLib.AlgebraicTensorCoordinates.DefinedOver
open CategoryTheory MonoidalCategory Semisimple
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {C : Type*} [Category* C]
    [MultifusionCategory k C] {K : IntermediateField ℚ k}
    {P : AlgebraicTensorCoordinates k C} (h : P.DefinedOver K)

private theorem nonzero_matrix {A B : Framed K C} {f : A.obj ⟶ B.obj} (hf : f ≠ 0) :
    ∃ u : A ⟶ B, u.val ≠ 0 := by
  by_contra! hn
  exact hf (AlgebraicFrame.spanning_over A.rational B.rational ⊥
    (fun g hg => hn ⟨g,hg⟩) f)

omit [IsAlgClosed k] in
private theorem normalizing_scalar (i : SimpleClass C)
    (a : Framed.simple K C i ⟶ Framed.simple K C i)
    (c : k) (hc : c • a.val = 𝟙 i.rep) : c ∈ K := by
  obtain ⟨t,ht⟩ := ((Framed.generators K C).scalars i).2 (End.of a)
  have e : (t : k) • 𝟙 i.rep = a.val :=
    congrArg (fun v : End (Framed.simple K C i) => v.asHom.val) ht
  have eq : c * (t : k) = 1 := by
    apply smul_left_injective k (id_nonzero i.rep)
    change (c * (t : k)) • 𝟙 i.rep = (1 : k) • 𝟙 i.rep
    rw [mul_smul, e, hc, one_smul]
  rw [eq_inv_of_mul_eq_one_left eq]
  exact inv_mem t.property

/-- A dual pair of simple representatives descends to the category of
matrices over the field of definition. -/
theorem pairing (i j : SimpleClass C) [ExactPairing i.rep j.rep] :
    letI := h.monoidal
    Nonempty (ExactPairing (Framed.simple K C i) (Framed.simple K C j)) := by
  let := h.monoidal
  let X := Framed.simple K C i
  let Y := Framed.simple K C j
  let ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  let := (simple_duals_of_semisimple k i.rep (ss _) (ss _)).2
  obtain ⟨h1,h2⟩ := exactPairing_maps_ne_zero i.rep j.rep (id_nonzero _)
  obtain ⟨u,hu⟩ := nonzero_matrix (A := 𝟙_ (Framed K C)) (B := X ⊗ Y) h1
  obtain ⟨v,hv⟩ := nonzero_matrix (A := Y ⊗ X) (B := 𝟙_ (Framed K C)) h2
  obtain ⟨c,p,hc,he⟩ := exists_normalized_pairing (X := i.rep) (Y := j.rep) k
    (finrank_endomorphism_simple_eq_one k i.rep) hu hv
  let a : X ⟶ X := (λ_ X).inv ≫ u ▷ X ≫ (α_ X Y X).hom ≫ X ◁ v ≫ (ρ_ X).hom
  have scale : c ∈ K := by
    apply normalizing_scalar i a c
    have e := p.evaluation_coevaluation'
    rw [hc,he] at e
    change c • ((λ_ i.rep).inv ≫ u.val ▷ i.rep ≫ (α_ i.rep j.rep i.rep).hom ≫
      i.rep ◁ v.val ≫ (ρ_ i.rep).hom) = 𝟙 _
    rw [← Linear.comp_smul, ← Linear.smul_comp, ← MonoidalLinear.smul_whiskerRight,
      ← Category.assoc _ _ (ρ_ i.rep).hom, ← Category.assoc _ _ (ρ_ i.rep).hom, e]
    simp
  let cup : 𝟙_ (Framed K C) ⟶ X ⊗ Y :=
    ⟨c • u.val, AlgebraicFrame.DefinedOver.smul u.property scale⟩
  refine ⟨⟨cup,v,Subtype.ext ?_,Subtype.ext ?_⟩⟩
  · have e := p.coevaluation_evaluation'
    rw [hc,he] at e
    exact e
  · have e := p.evaluation_coevaluation'
    rw [hc,he] at e
    exact e

end CatLib.AlgebraicTensorCoordinates.DefinedOver
