/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:04:16 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.BasicFiber
public import CatLib.CategoryTheory.Abelian.FiniteWattsEvaluation

/-! # Extending natural transformations from the simple projective covers -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteAbelianCategory
open CategoryTheory Limits Category
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M]


local notation "P" => SimpleProjectiveCovers.obj (SimpleProjectiveCovers.choose k M)
variable {D : Type*} [Category* D] [Abelian D]
    {F G : M ⥤ D} [F.Additive] [PreservesFiniteColimits F]

theorem generates_basic : GeneratesByFiniteSums (basicGenerator k M) :=
  fun X => ⟨_,_,FiniteRightAdjoint.epi_basisDesc k _ X (basicGenerator_isSeparator k M)⟩

theorem cover_ext {a b : F ⟶ G} (h : ∀ i, a.app (P i) = b.app (P i)) : a = b := by
  apply TensorPresentation.natTrans_ext _ (generates_basic k)
  let := finite_simples (k := k) (C := M)
  let := Fintype.ofFinite (SimpleClass M)
  have e : ∑ i, F.map (biproduct.π P i) ≫ F.map (biproduct.ι P i) = 𝟙 (F.obj (⨁ P)) := by
    simp_rw [← F.map_comp]
    erw [← F.map_sum,biproduct.total,F.map_id]
  change a.app (⨁ P) = b.app (⨁ P)
  rw [← id_comp (a.app _),← id_comp (b.app _),← e]
  simp only [Preadditive.sum_comp,assoc,a.naturality,b.naturality,h]

/-- Morphisms on the covers extend precisely when they intertwine all maps
between the covers. The source functor must be right exact. -/
theorem extend_covers [G.Additive] (u : ∀ i, F.obj (P i) ⟶ G.obj (P i))
    (h : ∀ i j (f : P i ⟶ P j), F.map f ≫ u j = u i ≫ G.map f) :
    ∃! a : F ⟶ G, ∀ i, a.app (P i) = u i := by
  let := finite_simples (k := k) (C := M)
  let := Fintype.ofFinite (SimpleClass M)
  let v : F.obj (⨁ P) ⟶ G.obj (⨁ P) :=
    ∑ i, F.map (biproduct.π P i) ≫ u i ≫ G.map (biproduct.ι P i)
  have comp (i) : F.map (biproduct.ι P i) ≫ v = u i ≫ G.map (biproduct.ι P i) := by
    unfold v
    rw [Preadditive.comp_sum,Finset.sum_eq_single i]
    · rw [← F.map_comp_assoc,biproduct.ι_π_self,F.map_id,id_comp]
    · intro j _ ne
      rw [← F.map_comp_assoc,biproduct.ι_π_ne _ ne.symm,F.map_zero,zero_comp]
    · simp
  have intertwine (f : (⨁ P) ⟶ (⨁ P)) : F.map f ≫ v = v ≫ G.map f := by
    have e : ∑ i, F.map (biproduct.π P i) ≫ F.map (biproduct.ι P i) = 𝟙 (F.obj (⨁ P)) := by
      simp_rw [← F.map_comp]
      erw [← F.map_sum,biproduct.total,F.map_id]
    rw [← id_comp (F.map f ≫ v),← id_comp (v ≫ G.map f),← e]
    simp only [Preadditive.sum_comp,assoc,← assoc (F.map (biproduct.ι P _)) v,comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [← G.map_comp,← F.map_comp_assoc (biproduct.ι P i) f]
    refine congrArg (fun z => F.map (biproduct.π P i) ≫ z) ?_
    conv_rhs =>
      rw [← comp_id (biproduct.ι P i ≫ f),← biproduct.total (f := P),Preadditive.comp_sum,
        G.map_sum,Preadditive.comp_sum]
    unfold v
    rw [Preadditive.comp_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← F.map_comp_assoc,← assoc,h,assoc,← G.map_comp,assoc,assoc]
  obtain ⟨a,ha,_⟩ := TensorPresentation.existsUnique_natTrans _ (F := F) (G := G)
    (generates_basic k) v intertwine
  have p (i) : a.app (P i) = u i := by
    have d := comp i
    change a.app (⨁ P) = v at ha
    rw [← ha, a.naturality] at d
    exact (cancel_mono (G.map (biproduct.ι P i))).mp d
  exact ⟨a,p,fun b hb => cover_ext k fun i => (hb i).trans (p i).symm⟩

end CatLib.FiniteAbelianCategory
