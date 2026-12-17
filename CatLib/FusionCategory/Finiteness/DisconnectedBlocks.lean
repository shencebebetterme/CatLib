/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:08:22 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.OrthogonalSum
public import CatLib.FusionCategory.Dimension.MultifusionBlock
public import CatLib.TensorCategory.Module.BlockMoritaIdeals

/-! # Splitting a disconnected multifusion category into two diagonal blocks -/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory Limits MonoidalCategory MonoidalPreadditive
open scoped CatLib.AbelianProduct CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]

private theorem unit_projectors_sum {U V : C} (b : 𝟙_ C ≅ U ⊞ V) :
    (leftUnitRetract b).r ≫ (leftUnitRetract b).i +
      (rightUnitRetract b).r ≫ (rightUnitRetract b).i = 𝟙 _ := by
  change (b.hom ≫ biprod.fst) ≫ (biprod.inl ≫ b.inv) +
    (b.hom ≫ biprod.snd) ≫ (biprod.inr ≫ b.inv) = _
  calc
    _ = b.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ b.inv := by
      simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    _ = _ := by simp

omit [MonoidalCategory C] in
/-- Applying an additive functor that kills the complementary summand turns
the first summand inclusion into an isomorphism. -/
private theorem isIso_map_of_complement {U V I : C} (u : Retract U I) (v : Retract V I)
    (sum : u.r ≫ u.i + v.r ≫ v.i = 𝟙 I) {D : Type*} [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (z : IsZero (F.obj V)) : IsIso (F.map u.i) := by
  refine ⟨⟨F.map u.r, by rw [← F.map_comp, u.retract, F.map_id], ?_⟩⟩
  have h := congrArg F.map sum
  simpa only [F.map_add, F.map_comp, z.eq_zero_of_src (F.map v.i), comp_zero, add_zero, F.map_id] using h

variable (k : Type*) [Field k] {D : Type*} [Category* D] [MultifusionCategory k D]
    {S T : ObjectProperty D} (hs : IsSerreTensorIdeal S) (ht : IsSerreTensorIdeal T)
    (disj : ∀ X, S X → T X → IsZero X) (split : ∀ X, ∃ A B, S A ∧ T B ∧ Nonempty (X ≅ A ⊞ B))
    {U V : D} (b : 𝟙_ D ≅ U ⊞ V) (su : S U) (tv : T V)

include hs ht disj in
private theorem prop_iff_mem_block {I J : D} (i : Retract I (𝟙_ D)) (j : Retract J (𝟙_ D))
    (sum : i.r ≫ i.i + j.r ≫ j.i = 𝟙 _) (si : S I) (tj : T J) (X : D) :
    S X ↔ block i i X := by
  let := hs.toIsSerreClass
  constructor
  · intro x
    exact ⟨isIso_map_of_complement i j sum (tensorRight X) (disj _ (hs.tensor_left J X x) (ht.tensor_right J X tj)),
      isIso_map_of_complement i j sum (tensorLeft X) (disj _ (hs.tensor_right X J x) (ht.tensor_left X J tj))⟩
  · intro x
    exact S.prop_of_iso (rowIso i i ⟨X,x⟩) (hs.tensor_right I X si)

include hs ht disj su tv in
/-- The first of two disjoint two-sided tensor ideals is the full diagonal block
on its portion of the unit. -/
theorem left_ideal_eq_block : S = block (leftUnitRetract b) (leftUnitRetract b) := by
  funext X
  exact propext (prop_iff_mem_block k hs ht disj _ _ (unit_projectors_sum b) su tv X)

include hs ht disj su tv in
/-- The complementary ideal is the diagonal block on the other unit summand. -/
theorem right_ideal_eq_block : T = block (rightUnitRetract b) (rightUnitRetract b) := by
  funext X
  exact propext (prop_iff_mem_block k ht hs (fun X t s => disj X s t) _ _
    ((add_comm _ _).trans (unit_projectors_sum b)) tv su X)

include hs ht disj in
private theorem rank_lt_of_missing_ideal {W : D} (w : Retract W (𝟙_ D)) (eqS : S = block w w)
    (nonzero : ∃ Y, T Y ∧ ¬ IsZero Y) :
    Nat.card (SimpleClass (Block w w)) < Nat.card (SimpleClass D) := by
  classical
  let := hs.toIsSerreClass
  let := ht.toIsSerreClass
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let : Finite (SimpleClass (Block w w)) := Finite.of_injective _ (diagonalLabels k w).injective
  let := Fintype.ofFinite (SimpleClass (Block w w))
  let := Fintype.ofFinite (SimpleClass D)
  obtain ⟨Y,t,nz⟩ := nonzero
  obtain ⟨Z,hZ,i,mi⟩ := (LocallyFinite.finite_length (k := k) Y).exists_simple_mono nz
  have tz := T.prop_of_mono i t
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_of_notMem (diagonalLabels k w) (diagonalLabels k w).injective
      (b := SimpleClass.of Z)
  rintro ⟨p,hp⟩
  let := simple_diagonal_obj k w p.rep
  obtain ⟨iso⟩ := SimpleClass.of_eq_iff.mp hp
  have sp : S p.rep.obj := eqS.symm ▸ p.rep.property
  exact Simple.not_isZero Z (disj Z (S.prop_of_iso iso sp) tz)

include hs ht disj split su tv in
/-- A binary ideal splitting is a product decomposition by a linear monoidal
equivalence. The functor from the two diagonal blocks sends a pair to its biproduct. -/
theorem exists_product_equivalence :
    letI := diagonalMonoidal k (leftUnitRetract b)
    letI := diagonalMonoidal k (rightUnitRetract b)
    ∃ e : (Block (leftUnitRetract b) (leftUnitRetract b) ×
      Block (rightUnitRetract b) (rightUnitRetract b)) ≌ D,
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  let u := leftUnitRetract b
  let v := rightUnitRetract b
  let := diagonalMonoidal k u
  let := diagonalMonoidal k v
  have eqS := left_ideal_eq_block k hs ht disj b su tv
  have eqT := right_ideal_eq_block k hs ht disj b su tv
  subst S T
  let := hs.toIsSerreClass
  let := ht.toIsSerreClass
  let F := ModuleDirectSum.sumFunctor (block u u) (block v v)
  let := ModuleDirectSum.sumFunctor_isEquivalence disj split
  let : F.Monoidal := orthogonalSumMonoidal k b fun X Y => ⟨
    disj _ (hs.tensor_right _ _ X.property) (ht.tensor_left _ _ Y.property),
    disj _ (hs.tensor_left _ _ X.property) (ht.tensor_right _ _ Y.property)⟩
  exact ⟨F.asEquivalence, ModuleDirectSum.sumFunctor_linear k _ _, ⟨inferInstanceAs F.Monoidal⟩⟩

/-- A decomposable multifusion category admits a product decomposition into
two nonzero diagonal blocks, each of strictly smaller rank. -/
theorem exists_smaller_blocks (hc : ¬ IsIndecomposableMultitensorCategory D) :
    ∃ (U V : D) (b : 𝟙_ D ≅ U ⊞ V),
      let u := leftUnitRetract b
      let v := rightUnitRetract b
      letI := diagonalMonoidal k u
      letI := diagonalMonoidal k v
      Nat.card (SimpleClass (Block u u)) < Nat.card (SimpleClass D) ∧
      Nat.card (SimpleClass (Block v v)) < Nat.card (SimpleClass D) ∧
      ∃ e : (Block u u × Block v v) ≌ D, e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  classical
  unfold IsIndecomposableMultitensorCategory at hc
  push Not at hc
  obtain ⟨S,T,hs,ht,disj,split,ns,nt⟩ := hc
  obtain ⟨U,V,su,tv,⟨b⟩⟩ := split (𝟙_ D)
  have eqS := left_ideal_eq_block k hs ht disj b su tv
  have eqT := right_ideal_eq_block k hs ht disj b su tv
  exact ⟨U,V,b,rank_lt_of_missing_ideal k hs ht disj _ eqS nt,
    rank_lt_of_missing_ideal k ht hs (fun X t s => disj X s t) _ eqT ns,
    exists_product_equivalence k hs ht disj split b su tv⟩

end CatLib.BlockMorita
