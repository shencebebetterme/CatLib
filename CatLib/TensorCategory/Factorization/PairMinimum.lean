/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:35:19 +08:00
-/
module

public import CatLib.TensorCategory.Module.MinimalCoverDimension
public import CatLib.TensorCategory.Factorization.Simple

/-! # Simultaneous minimization of projective covers under two tensor actions -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace FiniteFactorization

variable (k : Type*) [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category* A] [Category* B] [Category* C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]

private theorem lower_bound (F : A ⥤ B) [F.Additive] (P : SimpleProjectiveCovers A)
    (c : ℝ) (bound : ∀ i, ∀ {S : B} (s : S ⟶ F.obj (P.obj i)) [Projective S] [Epi s],
      c * fpDim k (P.obj i) ≤ fpDim k S)
    (R : A) [Projective R] {S : B} (s : S ⟶ F.obj R) [Projective S] [Epi s] :
    c * fpDim k R ≤ fpDim k S := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := A)
  let := Fintype.ofFinite (SimpleClass A)
  choose Q q hq using fun i => FiniteAbelianCategory.exists_projective_cover k (F.obj (P.obj i))
  let J := (j : SimpleClass A) × Fin (Module.finrank k (R ⟶ j.rep))
  let V (a : J) := P.obj a.1
  let W (a : J) := Q a.1
  let e : R ≅ ⨁ V := P.decomposition k (split_of_isAlgClosed A k) R
  have := preservesLargeFiniteBiproduct F V
  let d : F.obj R ≅ ⨁ (F.obj ∘ V) := F.mapIso e ≪≫ F.mapBiproduct V
  let t : ∀ a : J, W a ⟶ (F.obj ∘ V) a := fun a => q a.1
  have hc := IsProjectiveCover.biproduct_map k (p := t) (fun a => hq a.1)
  refine le_trans ?_ (hc.fpDim_le k (𝟭 B) (s ≫ d.hom))
  change _ ≤ fpDim k (⨁ W)
  rw [fpDim_iso k e,fpDim_biproduct,fpDim_biproduct,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have := (hq a.1).epi
  have := (hq a.1).projective
  exact bound a.1 (q a.1)

private theorem cover_pos (P : SimpleProjectiveCovers A) (a : SimpleClass A) :
    0 < fpDim k (P.obj a) := by
  have := (P.isCover a).epi
  exact fpDim_of_nonzero k fun z =>
    Simple.not_isZero _ (IsZero.of_epi_eq_zero (P.π a) (z.eq_zero_of_src _))

variable (i : A ⥤ B) [i.Additive] (j : C ⥤ B) [j.Additive]

theorem pair_minimum (Z : B) :
    ∃ (P : A) (Q : C) (T : B) (q : T ⟶ (i.obj P ⊗ Z) ⊗ j.obj Q),
      Projective P ∧ Projective Q ∧ 0 < fpDim k P ∧ 0 < fpDim k Q ∧
      IsProjectiveCover q ∧ ∀ (U : A) [Projective U] (V : C) [Projective V]
      {S : B} (s : S ⟶ (i.obj U ⊗ Z) ⊗ j.obj V) [Projective S] [Epi s],
      fpDim k T / fpDim k P / fpDim k Q * fpDim k V * fpDim k U ≤ fpDim k S := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := A)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass A)
  let := Fintype.ofFinite (SimpleClass C)
  have := RingCategory.simpleUnit (C := A) k
  have := RingCategory.simpleUnit (C := C) k
  let : Nonempty (SimpleClass A) := ⟨SimpleClass.of (𝟙_ A)⟩
  let : Nonempty (SimpleClass C) := ⟨SimpleClass.of (𝟙_ C)⟩
  let P := SimpleProjectiveCovers.choose k A
  let Q := SimpleProjectiveCovers.choose k C
  choose T q hq using fun a : SimpleClass A × SimpleClass C =>
    FiniteAbelianCategory.exists_projective_cover k ((i.obj (P.obj a.1) ⊗ Z) ⊗ j.obj (Q.obj a.2))
  let ratio (a : SimpleClass A × SimpleClass C) :=
    fpDim k (T a) / fpDim k (P.obj a.1) / fpDim k (Q.obj a.2)
  obtain ⟨a,_,least⟩ := Finset.exists_min_image Finset.univ ratio Finset.univ_nonempty
  refine ⟨_,_,_,q a,(P.isCover a.1).projective,(Q.isCover a.2).projective,cover_pos k P a.1,
    cover_pos k Q a.2,hq a,?_⟩
  intro U hU V hV S s hS es
  refine lower_bound k (i ⋙ tensorRight Z ⋙ tensorRight (j.obj V)) P
    (ratio a * fpDim k V) ?_ U s
  intro x R f hR ef
  rw [mul_right_comm]
  refine lower_bound k (j ⋙ tensorLeft (i.obj (P.obj x) ⊗ Z)) Q (ratio a * fpDim k (P.obj x)) ?_ V f
  intro y L g hL eg
  rw [mul_right_comm]
  refine le_trans ?_ ((hq (x,y)).fpDim_le k (𝟭 B) g)
  exact (le_div_iff₀ (cover_pos k P x)).mp
    ((le_div_iff₀ (cover_pos k Q y)).mp (least (x,y) (Finset.mem_univ _)))

end FiniteFactorization
end CatLib
