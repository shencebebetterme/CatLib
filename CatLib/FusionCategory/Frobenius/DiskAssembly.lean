/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:31:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskSlots

/-! # Assembling maps on the disk pieces

The coproduct property is preserved by pairing two families of points.
In particular it applies to the full invariant space of every tensor
product of multidegree pieces.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)


section
variable {I H : Type} {A : I → C} {D : H → C} {X Y Z : Ind C}

/-- Any prescribed values on these finite points extend to a map. -/
def Assembly (x : ∀ i, (J).obj (A i) ⟶ X) : Prop :=
  ∀ {Z : Ind C} (u : ∀ i, (J).obj (A i) ⟶ Z), ∃ g : X ⟶ Z, ∀ i, x i ≫ g = u i

omit [FusionCategory ℂ C] [BraidedCategory C] in
theorem Assembly.map {x : ∀ i, (J).obj (A i) ⟶ X} (h : Assembly x)
    (F : Ind C ⥤ Ind C) [F.IsLeftAdjoint] (u : ∀ i, F.obj ((J).obj (A i)) ⟶ Z) :
    ∃ g : F.obj X ⟶ Z, ∀ i, F.map (x i) ≫ g = u i := by
  let adj := Adjunction.ofIsLeftAdjoint F
  obtain ⟨g,hg⟩ := h (fun i => adj.homEquiv _ _ (u i))
  refine ⟨(adj.homEquiv _ _).symm g,fun i => ?_⟩
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left,Equiv.apply_symm_apply,hg]

theorem Assembly.pairing {x : ∀ i, (J).obj (A i) ⟶ X} {y : ∀ j, (J).obj (D j) ⟶ Y}
    (hx : Assembly x) (hy : Assembly y) :
    Assembly (A := fun p : I × H => A p.1 ⊗ D p.2)
      (fun p : I × H => IndTensor.pair (x p.1) (y p.2)) := by
  intro W u
  choose v hv using fun i => hy.map (tensorL ((J).obj (A i)))
    (fun j => (comparison (A i) (D j)).hom ≫ u (i,j))
  obtain ⟨g,hg⟩ := hx.map (tensorR Y) v
  refine ⟨g,?_⟩
  rintro ⟨i,j⟩
  change IndTensor.pair (x i) (y j) ≫ g = _
  rw [← pair_tensorR, Category.assoc,hg,← pair_tensorL,Category.assoc,hv,pair_comparison_assoc]

end

variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]
local notation "Q" => (⨁ F)

abbrev Index (I : Type) [Fintype I] := Σ n : ℕ, ↥(contents I n)

abbrev part (a : Index I) := piece F a.1 a.2.val

abbrev inclusion (a : Index I) : (J).obj (part F a) ⟶ total Q :=
  pieceSlot F a.1 a.2.val

theorem assembly : Assembly (A := part F) (inclusion F) := by
  intro W u
  refine ⟨Sigma.desc (fun n => ∑ c : ↥(contents I n), (J).map (toPiece F n c.val) ≫ u ⟨n,c⟩),?_⟩
  rintro ⟨n,c⟩
  change ((J).map (fromPiece F n c.val) ≫ IndAlgebra.incl Q n) ≫ _ = _
  rw [Category.assoc,IndAlgebra.incl,Sigma.ι_comp_desc,Preadditive.comp_sum,
    Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
  · rw [← Functor.map_comp_assoc,fromPiece_toPiece,CategoryTheory.Functor.map_id,Category.id_comp]
  · intro d _ hd
    rw [← Functor.map_comp_assoc,fromPiece_toPiece_ne F _ (fun e => hd (Subtype.ext e.symm)),
      Functor.map_zero,zero_comp]

theorem joint_parts : Joint (A := part F) (inclusion F) := by
  intro W f g h
  apply joint Q
  intro n
  have eq : (𝟙 ((J).obj (obj Q n))) =
      ∑ c : ↥(contents I n), (J).map (toPiece F n c.val ≫ fromPiece F n c.val) := by
    simp only [toPiece,fromPiece,image.fac]
    have he : (∑ c : ↥(contents I n), projector F n c.val) = 𝟙 _ :=
      (Finset.sum_attach (contents I n) (projector F n)).trans (sum_projector F n)
    rw [← Functor.map_sum,he,CategoryTheory.Functor.map_id]
  rw [← Category.id_comp (IndAlgebra.incl Q n),eq,Preadditive.sum_comp,
    Preadditive.sum_comp,Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro c _
  simpa only [Functor.map_comp,inclusion,pieceSlot,Category.assoc] using
    congrArg (fun v => (J).map (toPiece F n c.val) ≫ v) (h ⟨n,c⟩)

end CatLib.Frobenius.Disk
