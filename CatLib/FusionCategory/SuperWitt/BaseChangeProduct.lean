/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:23:52 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.BaseChange
public import CatLib.FusionCategory.Witt.Regroup
public import CatLib.FusionCategory.Dimension.MugerDecomposition

/-! # Products under scalar extension to sVec

Two commuting nondegenerate factors `X,Y` in a slightly degenerate category
`Z` with joint centralizer `sVec` induce the relative product of their scalar
extensions. The two full subcategories in `Z` are the double centralizer and
the centralizer of `X`. In particular this applies to `Z = (X ⊠ Y) ⊠ sVec`.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y U : Witt.Model k} {Z : Model k}

/-- The base embedding has image the full subcategory of transparent objects. -/
theorem Model.base_mem (Z : Model k) (W : Z.C) :
    (⊤ : ClosedSimpleClasses k Z.C).centralizer.property W ↔ Z.base.F.essImage W := by
  rw [Z.transparent_eq, FusionImage.property]

/-- A full fusion subcategory containing `X` and the symmetric center and in
which `X′ = sVec` is a copy of the scalar extension of `X` inside `Z`. -/
theorem exists_baseChange_subcategory [Fintype (SimpleClass Z.C)]
    (j : LinearBraidedEmbedding k X.C Z.C) (S : ClosedSimpleClasses k Z.C)
    (hj : ∀ V, S.property (j.F.obj V))
    (hb : (⊤ : ClosedSimpleClasses k Z.C).centralizer ≤ S)
    (test : ∀ W, S.property W → (Z.base.F.essImage W ↔ ∀ V, Centralizes (j.F.obj V) W)) :
    ∃ M : Model k, ∃ i : Subcategory M Z,
      Nonempty (LinearBraidedEquivalence k X.tensorSVec.C M.C) ∧ i.image = S := by
  let P := S.property
  have h (V : SVec k) : P (Z.base.F.obj V) := (ClosedSimpleClasses.property_le_iff _ S).mpr hb _
    ((Z.base_mem _).mpr (Z.base.F.obj_mem_essImage V))
  let := S.fusionCategory
  let := BraidedFusionCategory.ofExisting k S.Category
  let b := Z.base.toLinearBraidedEmbedding.restrict P h
  let a := j.restrict P hj
  have t (W : S.Category) : b.F.essImage W ↔ ∀ V, Centralizes (a.F.obj V) W := by
    rw [show b.F.essImage W ↔ Z.base.F.essImage W.obj from
      Z.base.toLinearBraidedEmbedding.restrict_essImage P h W, test W.obj W.property]
    exact forall_congr' fun V => centralizes_map_iff P.ι (a.F.obj V) W
  let M : Model k := {
    C := S.Category
    base := {
      toLinearBraidedEmbedding := b
      transparent := fun W => by
        constructor
        · intro w V
          have e := (Z.base.toLinearBraidedEmbedding.restrict_essImage P h W).mp w
          exact (centralizes_map_iff P.ι W V).mp ((Z.base.transparent _).mp e V.obj)
        · intro w
          exact (t W).mpr fun V => (w _).symm } }
  let i : Subcategory M Z := {
    j := { F := P.ι, ff := Functor.FullyFaithful.ofFullyFaithful P.ι }
    compatible := fun _ => Iff.rfl }
  refine ⟨M,i,⟨baseChangeEquivalence (X := X) (Z := M) a t⟩,?_⟩
  apply SetLike.ext
  intro x
  change P.ι.essImage x.rep ↔ S.mem x
  rw [← S.simple_rep]
  exact ⟨fun ⟨W,⟨e⟩⟩ => P.prop_of_iso e W.property, fun w => ⟨⟨_,w⟩,⟨Iso.refl _⟩⟩⟩

/-- A nondegenerate subcategory `X ⊂ Z` and its slightly degenerate centralizer
`B` exhibit `Z = (X ⊠ sVec) ⊠_{sVec} B`. The left factor is `X′′` in `Z`. -/
theorem exists_baseChange_product {B : Model k}
    (j : LinearBraidedEmbedding k X.C Z.C) (m : LinearBraidedEmbedding k B.C Z.C)
    (test : ∀ W, m.F.essImage W ↔ ∀ V, Centralizes (j.F.obj V) W) :
    ∃ A : Model k, Nonempty (LinearBraidedEquivalence k X.tensorSVec.C A.C) ∧
      Nonempty (Product A B Z) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Z.C)
  let := Fintype.ofFinite (SimpleClass Z.C)
  let S := FusionImage.classes k j.F j.ff
  let K := (⊤ : ClosedSimpleClasses k Z.C).centralizer
  have eq : S.centralizer ⊓ S.centralizer.centralizer = K := by
    rw [← ClosedSimpleClasses.centralizer_sup,
      S.sup_centralizer_of_nondegenerate (FusionImage.nondegenerate_image k j.F j.ff X.nd)]
  have left (W : Z.C) (h : S.centralizer.centralizer.property W) :
      Z.base.F.essImage W ↔ ∀ V, Centralizes (j.F.obj V) W := by
    rw [← Z.base_mem, ← j.centralizer_mem]
    change K.property W ↔ S.centralizer.property W
    rw [← eq, ClosedSimpleClasses.property_inf]
    exact and_iff_left h
  obtain ⟨A,i,ea,hi⟩ := exists_baseChange_subcategory (X := X) (Z := Z) j S.centralizer.centralizer
    (fun V => (ClosedSimpleClasses.property_le_iff S _).mpr S.le_centralizer_centralizer _
      ((FusionImage.property k j.F j.ff _).mpr (j.F.obj_mem_essImage V)))
    (ClosedSimpleClasses.centralizer_antitone le_top) left
  refine ⟨A,ea,⟨{
    left := i.j
    right := m
    centralizer := ?_
    base_transparent := fun V => (Z.base.transparent _).mp ((i.compatible _).mp
      ((A.base.F ⋙ i.j.F).obj_mem_essImage V)) }⟩⟩
  intro W
  rw [← i.mem, test, ← j.centralizer_mem, hi, ClosedSimpleClasses.centralizer_triple]

/-- Extension of two commuting nondegenerate factors with transparent joint
centralizer gives complementary factors over `sVec` in the same ambient category. -/
theorem baseChange_decomposition
    (j : LinearBraidedEmbedding k X.C Z.C) (l : LinearBraidedEmbedding k Y.C Z.C)
    (comm : ∀ V W, Centralizes (j.F.obj V) (l.F.obj W))
    (joint : ∀ W, Z.base.F.essImage W ↔
      (∀ V, Centralizes (j.F.obj V) W) ∧ (∀ V, Centralizes (l.F.obj V) W)) :
    ∃ A B : Model k, Nonempty (LinearBraidedEquivalence k X.tensorSVec.C A.C) ∧
      Nonempty (LinearBraidedEquivalence k Y.tensorSVec.C B.C) ∧ Nonempty (Product A B Z) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Z.C)
  let := Fintype.ofFinite (SimpleClass Z.C)
  let S := FusionImage.classes k j.F j.ff
  have right (W : Z.C) (h : S.centralizer.property W) :
      Z.base.F.essImage W ↔ ∀ V, Centralizes (l.F.obj V) W :=
    (joint W).trans (and_iff_right ((j.centralizer_mem W).mp h))
  obtain ⟨B,m,eb,hm⟩ := exists_baseChange_subcategory (X := Y) (Z := Z) l S.centralizer
    (fun W => (j.centralizer_mem _).mpr fun V => comm V W)
    (ClosedSimpleClasses.centralizer_antitone le_top) right
  have test (W : Z.C) : m.j.F.essImage W ↔ ∀ V, Centralizes (j.F.obj V) W := by
    rw [← FusionImage.property k m.j.F m.j.ff, ← j.centralizer_mem]
    exact (congrFun (congrArg ClosedSimpleClasses.property hm) W).to_iff
  obtain ⟨A,ea,p⟩ := exists_baseChange_product (X := X) (B := B) (Z := Z) j m.j test
  exact ⟨A,B,ea,eb,p⟩

/-- Scalar extension takes an ordinary product to a sum in the super-Witt group. -/
theorem baseChange_add (p : Witt.Product X Y U) :
    classOf X.tensorSVec + classOf Y.tensorSVec = classOf U.tensorSVec := by
  let q := U.tensorSVecInclusion
  obtain ⟨A,B,⟨e⟩,⟨d⟩,⟨t⟩⟩ := baseChange_decomposition (X := X) (Y := Y) (Z := U.tensorSVec)
    (p.leftEmbedding.trans q) (p.rightEmbedding.trans q)
    (fun V W => (q.centralizes _ _).mpr ((p.centralizer _).mp (p.G.obj_mem_essImage W) V))
    (fun W => (U.tensorSVec_test W).trans (p.centralizes_comp_iff q.F W))
  exact (congrArg₂ (· + ·) (of_equivalence (X := X.tensorSVec) (Y := A) e)
    (of_equivalence (X := Y.tensorSVec) (Y := B) d)).trans t.add

end CatLib.SuperWitt
