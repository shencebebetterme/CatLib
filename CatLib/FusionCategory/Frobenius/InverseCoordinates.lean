/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:22:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreeBasis

/-! # Coordinates of the rectangular inverse trace tensor

Evaluate the second coordinate by a trace test. Cyclicity then
reduces the first coordinate to ordinary basis reconstruction.
This also proves independence from the auxiliary basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory Semisimple FusionCenter Module TreeFrame
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {C : Type*} [Category* C] {X Y : C} {k : Type*} [Field k] [IsAlgClosed k]
    [FusionCategory k C] (p : PivotalStructure C)
    {J T U : Type*} [Fintype J] [Fintype T] [Fintype U]
    (a : Basis J k (X ⟶ Y)) (c : Basis T k (Y ⟶ X)) (b : Basis U k (X ⟶ Y))

omit [Fintype J] [Fintype T] in
theorem inversePairing_coord (i : J) (j : T) (f : X ⟶ Y)
    (hf : ∀ g, comparisonTrace k p.iso Y (g ≫ f) = c.repr g j) :
    (a.tensorProduct c).repr (inversePairing p b) (i,j) = a.repr f i := by
  let u := fun t => (BlockNorm.exists_trace_test p (b.coord t)).choose
  have h (t : U) : c.repr (u t) j = b.repr f t := by
    rw [← hf,comparisonTrace_cyclic]
    exact (BlockNorm.exists_trace_test p (b.coord t)).choose_spec f
  change (a.tensorProduct c).repr (∑ t, b t ⊗ₜ[k] u t) (i,j) = _
  simp only [map_sum,Finsupp.finsetSum_apply,Basis.tensorProduct_repr_tmul_apply,h]
  have hx := congrArg (fun z => a.repr z i) (b.sum_repr f)
  simpa only [map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,smul_eq_mul,
    mul_comm] using hx

theorem inversePairing_independent : inversePairing p b = inversePairing p a := by
  let c := Module.finBasis k (Y ⟶ X)
  apply (a.tensorProduct c).repr.injective
  ext ⟨i,j⟩
  obtain ⟨f,hf⟩ := BlockNorm.exists_trace_test p (c.coord j)
  exact (inversePairing_coord p a c b i j f hf).trans (inversePairing_coord p a c a i j f hf).symm

namespace TreeFrame
variable {I : Type} [Fintype I] {L : I → C} [∀ i, Simple (L i)]
    {n m : I → Type} [∀ i, Fintype (n i)] [∀ i, Fintype (m i)]
    (hl : Function.Injective (fun i => SimpleClass.of (L i)))
    (r : TreeFrame L X n) (s : TreeFrame L Y m)
    (e : Pairs n m ≃ J) (d : Pairs m n ≃ T)

omit [Fintype J] [Fintype T] in
theorem inverse_entry (δ : k) (i : J) (j : T) :
    ((((r.basis k hl s).reindex e).tensorProduct ((s.basis k hl r).reindex d)).repr
      (δ • inversePairing p b)) (i,j) =
    δ * ((pivotalDimension k p (L (d.symm j).1))⁻¹ *
      (if e.symm i = opposite (d.symm j) then 1 else 0)) := by
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
  rw [inversePairing_coord p _ _ b i j
      ((pivotalDimension k p (L (d.symm j).1))⁻¹ • r.unitMap k s (opposite (d.symm j)))]
  · rw [Basis.repr_reindex_apply,TreeFrame.repr,map_smul,smul_eq_mul,coord_unit k hl]
  · intro g
    rw [Basis.repr_reindex_apply]
    exact trace_dual k hl s r p g (d.symm j)

variable (r₀ : TreeFrame L X n) (s₀ : TreeFrame L Y m)

omit [Fintype J] [Fintype T] in
theorem inverse_same (δ : k) (i : J) (j : T) :
    ((((r.basis k hl s).reindex e).tensorProduct ((s.basis k hl r).reindex d)).repr
      (δ • inversePairing p b)) (i,j) =
    ((((r₀.basis k hl s₀).reindex e).tensorProduct ((s₀.basis k hl r₀).reindex d)).repr
      (δ • inversePairing p b)) (i,j) := by
  rw [inverse_entry,inverse_entry]

include hl in
theorem trace_same (i : Pairs n m) (j : Pairs m n) :
    comparisonTrace k p.iso X (r.unitMap k s i ≫ s.unitMap k r j) =
      comparisonTrace k p.iso X (r₀.unitMap k s₀ i ≫ s₀.unitMap k r₀ j) := by
  have ht (a : TreeFrame L X n) (c : TreeFrame L Y m) :=
    trace_unit k a c p (a.unitMap k c i) (opposite j)
  have h := ht r s
  have h' := ht r₀ s₀
  rw [coord_unit k hl] at h h'
  exact h.trans h'.symm

end TreeFrame
end CatLib.Frobenius
