/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:34:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PullFrames

/-! # Cleared rows with independent presentations of the two endpoints

A simple summand can have a different presentation from the ambient
object even if the objects happen to be equal. Testing an individual
projection and cycling the trace only uses the trace of the identity
on the image of its summand.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree.SumFrame
open CategoryTheory MonoidalCategory FusionCenter Semisimple Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D : Type*} [Category* C] [Category* D] {k : Type} [Field k] [IsAlgClosed k]
    [FusionCategory k C] [FusionCategory k D]
    {I S : Type} {L : I → C} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} {δ : k} {d : FusionTree I × FusionTree I → ℕ}
    {a : Lattice k L d} {ar : S → Arrow L}
    (F : D ⥤ C) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    {X : D} (x : SumFrame L (F.obj X))
    (h : WordLattice p δ ar w a) (hw : IsNonarchimedean w)

omit [IsAlgClosed k] in
theorem orth_from (i : SimpleClass D) (y : SumFrame L (F.obj i.rep))
    (l : Lattice k L d) (w : AbsoluteValue k ℝ≥0) :
    ∃ n, ∃ b : Basis (Fin n) k (i.rep ⟶ X),
      ∀ f, norm y x l w (F.map f) = basisSize w b f := by
  obtain ⟨n,b,hb⟩ := orth y x l w
  let e := LinearEquiv.ofBijective (F.mapLinearMap k (X := i.rep) (Y := X))
    ⟨F.map_injective,F.map_surjective⟩
  refine ⟨n,b.map e.symm,fun f => ?_⟩
  change norm y x l w (e f) = _
  rw [hb]
  simp only [basisSize,Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_symm]

include h hw

theorem projection_le (i : SimpleClass D) (y : SumFrame L (F.obj i.rep)) {m : ℕ}
    (b : Basis (Fin m) k (i.rep ⟶ X))
    (hb : ∀ f, norm y x a w (F.map f) = basisSize w b f) (j : Fin m) :
    norm x y a w (F.map (projectionOfBasis k i b j)) ≤ (w δ)⁻¹ := by
  have hn : F.map (projectionOfBasis k i b j) ≠ 0 := by
    intro hz
    have he := comp_projectionOfBasis k i b (b j) j
    rw [F.map_injective (hz.trans (F.map_zero _ _).symm),comp_zero,
      Basis.repr_self,Finsupp.single_eq_same,one_smul] at he
    exact id_nonzero i.rep he.symm
  obtain ⟨u,hu,ht⟩ := test x y h _ hn
  obtain ⟨f,rfl⟩ := F.map_surjective u
  have he := trace y y h hw (𝟙 _) (𝟙 _)
  rw [Category.id_comp] at he
  have hi := he.trans (mul_le_one' (identity y h) (identity y h))
  rw [comparisonTrace_cyclic,← F.map_comp,comp_projectionOfBasis,F.map_smul,F.map_id,
    map_smul,smul_eq_mul,map_mul] at ht
  apply le_of_mul_le_mul_right _ hu
  refine ht.trans (mul_le_mul_right ?_ _)
  exact (mul_le_of_le_one_right bot_le hi).trans
    ((basisSize.coord w b f j).trans_eq (hb f).symm)

theorem frame_at [Fintype (SimpleClass D)]
    (y : ∀ i : SimpleClass D, SumFrame L (F.obj i.rep)) :
    ∃ r : BlockFrame SimpleClass.rep X,
      (∀ j, norm (y (r.label j)) x a w (F.map (r.ι j)) ≤ 1) ∧
      ∀ j, norm x (y (r.label j)) a w (F.map (r.π j)) ≤ (w δ)⁻¹ := by
  choose m b hb using fun i => orth_from F x i (y i) a w
  refine ⟨BlockFrame.ofSimpleBases b,fun j => ?_,fun j => ?_⟩
  · let u := (Fintype.equivFin (Σ i : SimpleClass D, Fin (m i))).symm j
    change norm (y u.1) x a w (F.map (b u.1 u.2)) ≤ 1
    rw [hb,basisSize]
    apply Finset.sup_le
    intro l _
    rw [Basis.repr_self_apply]
    split <;> simp
  · let u := (Fintype.equivFin (Σ i : SimpleClass D, Fin (m i))).symm j
    exact projection_le F x h hw u.1 (y u.1) (b u.1) (hb u.1) u.2

end CatLib.Frobenius.FusionTree.SumFrame
