/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:32:35 +08:00
-/
module

public import CatLib.Models.SlTwo.TadpoleSpectrum
public import CatLib.Models.SlTwo.TadpoleParameter
public import CatLib.Models.SlTwo.TadpolePath
public import CatLib.CategoryTheory.Monoidal.Duality.SelfPairing
import CatLib.FusionCategory.Frobenius.LocalTracePair

/-! # The self-pairing loop on the tadpole graph

Closing the decomposition of the identity on each translated simple
computes the sum of edge ratios. The common value is the loop of the
highest label, independent of all choices of self-pairing.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Tadpole
open CategoryTheory MonoidalCategory TensorLink Category Limits MonoidalPreadditive Finset
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {r : ℕ} {k : Type} [Field k] [IsAlgClosed k]
    {C : Type*} [Category.{0} C] [FusionCategory k C] {X : C} {G : Graph k r X}

theorem Edges.row [ExactPairing X X] (U : Edges G) {t : k}
    (h : η_ X X ≫ ε_ X X = t • 𝟙 (𝟙_ C)) (i : Fin (r+1)) :
    ∑ j ∈ univ.filter (fun j => step i j ≠ 0), (U.a i j : k) / U.a j i = t := by
  have total : ∑ j ∈ univ.filter (fun j => step i j ≠ 0), U.v i j ≫ U.u i j = 𝟙 _ := by
    rw [← U.total i]
    apply sum_subset (filter_subset _ _)
    intro j hj n
    have z : step i j = 0 := by simpa [hj] using n
    rw [(U.zero i j z).1,comp_zero]
  apply smul_left_injective k (id_nonzero (G.obj i))
  dsimp only
  have action : cup (k := k) (G.obj i) X ≫ cap (k := k) (G.obj i) X = t • 𝟙 (G.obj i) := by
    have a := tensorRightAdjunction_loop h (G.obj i)
    change tensorRightHomEquiv (G.obj i) X X (G.obj i ⊗ X) (𝟙 _) ≫
      (tensorRightHomEquiv (G.obj i ⊗ X) X X (G.obj i)).symm (𝟙 _) = _ at a
    simpa only [cup,cap,tensorRightHomEquiv,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,
      id_whiskerRight,id_comp,comp_id] using a
  rw [sum_smul, ← action]
  rw [← id_comp (cap (k := k) (G.obj i) X), ← id_whiskerRight (G.obj i ⊗ X) X, ← total, sum_whiskerRight,
    Preadditive.sum_comp, Preadditive.comp_sum]
  exact sum_congr rfl fun j hj => (U.close i j (mem_filter.mp hj).2).symm

namespace Alcove
variable (A : Alcove k r C)

/-- Chosen pairing from self-duality. The loop is independent of this choice. -/
abbrev pairing : ExactPairing A.gen A.gen := exactPairingCongrRight (X := A.gen) A.dual

/-- Rigidity invariant of the highest label, with no choice of pivotal structure. -/
def loop : k := endScalar k (A.pairing.coevaluation' ≫ A.pairing.evaluation')

theorem loop_eq [p : ExactPairing A.gen A.gen] :
    η_ A.gen A.gen ≫ ε_ A.gen A.gen = A.loop • 𝟙 (𝟙_ C) := by
  have a := SelfPairing.loop_eq (k := k) p A.pairing
    (fun f => ⟨endScalar k f, (HasScalarEnd.smul_id f).symm⟩)
  exact a.trans (HasScalarEnd.smul_id _).symm

theorem loop_map {D : Type*} [Category.{0} D] [FusionCategory k D]
    (B : Alcove k r D) (F : C ⥤ D) [F.Monoidal] [F.Linear k]
    (e : F.obj A.gen ≅ B.gen) : A.loop = B.loop := by
  let := A.pairing
  let := B.pairing
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  have w := SelfPairing.map_iso F e (fun f =>
    ⟨endScalar k f, (HasScalarEnd.smul_id f).symm⟩) A.loop_eq
  exact smul_left_injective k (id_nonzero (𝟙_ D)) (w.symm.trans B.loop_eq)

/-- There are exactly two independent endomorphisms of the generator square. -/
theorem square_finrank (h : 0 < r) :
    Module.finrank k (A.gen ⊗ A.gen ⟶ A.gen ⊗ A.gen) = 2 := by
  let := Fintype.ofEquiv _ A.label
  refine (hom_finrank_map_eq_sum_simples k (𝟭 C) _ _).trans ?_
  rw [← Equiv.sum_comp A.label]
  have eq (i : Fin (r+1)) :
      Module.finrank k ((A.label i).rep ⟶ A.gen ⊗ A.gen) = step (Fin.last r) i := A.rule _ _
  have eq' (i : Fin (r+1)) :
      Module.finrank k (A.gen ⊗ A.gen ⟶ (A.label i).rep) = step (Fin.last r) i :=
    (simple_hom_finrank_swap k _ _).symm.trans (eq i)
  simp only [Functor.id_obj,eq,eq']
  rw [sum_top h _ (by intro i z; rw [z,zero_mul])]
  simp [step,second]

private theorem ratios :
    ∃ x : ℕ → k, (∀ n, x n ≠ 0) ∧ x 0 = A.loop ∧
      (∀ n < r, (x n)⁻¹ + x (n+1) = A.loop) ∧ x r = 1 := by
  let := A.pairing
  obtain ⟨U⟩ := edges A.graph
  obtain ⟨p,q⟩ := forwardRatio_rec U.a (U.row A.loop_eq)
  exact ⟨_,forwardRatio_ne_zero U.a,p,q,forwardRatio_last U.a⟩

/-- The one-vertex tadpole is the tensor unit, with loop one. -/
theorem loop_rank_one (B : Alcove k 0 C) : B.loop = 1 := by
  obtain ⟨_,_,p,_,q⟩ := B.ratios
  exact p.symm.trans q

theorem loop_sq (h : 0 < r) : A.loop ^ 2 ≠ 1 := by
  obtain ⟨x,nz,p,q,_⟩ := A.ratios
  exact loop_sq_ne_one h x nz p q

theorem primitive [CharZero k] {z : k} (hz : z ≠ 0)
    (e : A.loop = -z - z⁻¹) : IsPrimitiveRoot z (2*r+3) := by
  obtain ⟨x,nz,p,q,w⟩ := A.ratios
  exact primitive_of_ratios x nz p q w hz e

theorem parameter [CharZero k] :
    ∃ z : k, IsPrimitiveRoot z (2*r+3) ∧ A.loop = -z - z⁻¹ := by
  obtain ⟨x,nz,p,q,w⟩ := A.ratios
  exact exists_parameter x nz p q w

variable [CharZero k] {D : Type*} [Category.{0} D] [FusionCategory k D] (B : Alcove k r D)

/-- Equality of the two loop scalars is equivalent to the existence of a
tensor structure on any linear functor matching the simple labels. -/
theorem monoidal_iff (F : C ⥤ D) [F.Additive] [F.Linear k]
    (e : ∀ i, (B.label i).rep ≅ F.obj (A.label i).rep) :
    Nonempty F.Monoidal ↔ A.loop = B.loop := by
  constructor
  · rintro ⟨m⟩
    exact A.loop_map B F (e _).symm
  intro eq
  let := A.pairing
  let := B.pairing
  obtain ⟨U⟩ := edges A.graph
  obtain ⟨V⟩ := edges B.graph
  have row := U.row A.loop_eq
  rw [eq] at row
  obtain ⟨P,p⟩ := A.selfDualLink B F e
    (match_of_ratio U V (ratio_eq_of_row U.a V.a row (V.row B.loop_eq)))
  exact p.monoidal_of_even (A.unitIso B F e) A.graph.oneNew r A.graph.covers

/-- A label-preserving tensor equivalence reconstructed from the loop. -/
theorem tensor (h : A.loop = B.loop) :
    ∃ E : C ≌ D, E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      ∀ i, Nonempty (E.functor.obj (A.label i).rep ≅ (B.label i).rep) := by
  obtain ⟨E,l,⟨g⟩⟩ := A.labels.equivalence (k := k) B.labels
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨E,l,(A.monoidal_iff B E.functor g).mpr h,fun i => ⟨(g i).symm⟩⟩

end Alcove
end CatLib.SlTwo.Tadpole
