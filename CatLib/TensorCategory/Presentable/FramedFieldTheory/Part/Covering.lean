/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Coverings of simplicial sets.
-/
public import CatLib.HigherCategory.Cobordism.SequentialWeakEquivalence
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

@[expose] public section
/-! # Coverings of simplicial sets -/

universe u

open CategoryTheory Opposite Simplicial HomotopicalAlgebra HigherCat Limits MonoidalCategory
  CartesianMonoidalCategory

open scoped SSet.modelCategoryQuillen

namespace BraidedDualizability.FramedPart

variable {M Z M' Z' : SSet.{u}}

/-- A map of simplicial sets is a covering when a simplex above is determined, uniquely, by the
simplex below and by its image under any simplicial operator. -/
def IsCovering (p : M ⟶ Z) : Prop :=
  ∀ ⦃d d' : SimplexCategoryᵒᵖ⦄ (θ : d ⟶ d') (z : Z.obj d) (x : M.obj d'),
    p.app d' x = Z.map θ z → ∃! s, p.app d s = z ∧ M.map θ s = x

/-- The image under an operator of the simplex of a map out of a standard simplex. -/
theorem map_yonedaEquiv {m n : ℕ} (w : Δ[n] ⟶ M) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    M.map θ.op (SSet.yonedaEquiv w) = w.app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm θ) :=
  (NatTrans.naturality_apply w θ.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))).symm.trans
    (congrArg _ (SSet.stdSimplex.objEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      exact Category.comp_id θ)))

namespace IsCovering

variable {p : M ⟶ Z} (hp : IsCovering p) {p' : M' ⟶ Z'} (hp' : IsCovering p')
include hp

/-- Two simplices with the same image and one common image under an operator are equal. -/
theorem eq_of_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') {s t : M.obj d}
    (h : p.app d s = p.app d t) (hθ : M.map θ s = M.map θ t) : s = t :=
  (hp θ (p.app d t) (M.map θ t) (NatTrans.naturality_apply p θ t)).unique ⟨h, hθ⟩ ⟨rfl, rfl⟩

/-- A covering is a Kan fibration. -/
theorem fibration : Fibration p := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {u v} sq ↦ ?_⟩
  let q := SSet.yonedaEquiv v
  let f := fun k (hk : k ≠ i) ↦ SSet.yonedaEquiv (SSet.horn.ι i k hk ≫ u)
  have hq : ∀ k hk, p.app _ (f k hk) = Z.δ k q := fun k hk ↦ by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, sq.w,
      SSet.horn.ι_ι_assoc]
  obtain ⟨k₀, hk₀⟩ := exists_ne i
  obtain ⟨s, ⟨hsq, hs⟩, -⟩ := hp (SimplexCategory.δ k₀).op q (f k₀ hk₀) (hq k₀ hk₀)
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm s, fac_left := SSet.horn.hom_ext' fun k hk ↦ ?_,
             fac_right := ?_ }⟩⟩
  · rw [SSet.horn.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
    obtain ⟨c₀, hc₀⟩ := Fin.exists_succAbove_eq (y := k₀) (x := i) hk₀.symm
    obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq (y := k) (x := i) hk.symm
    refine hp.eq_of_map (SimplexCategory.const ⦋0⦌ ⦋n⦌ c).op
      (((NatTrans.naturality_apply p _ s).trans (congrArg (Z.δ k) hsq)).trans (hq k hk).symm) ?_
    let e := fun (a : Fin (n + 2)) (ha : a ≠ i) (b : Fin (n + 1)) ↦
      (SSet.horn.ι i a ha).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ b))
    have he : ∀ a ha b, (e a ha b).1 = SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (a.succAbove b)) := fun a ha b ↦
      (NatTrans.congr_app (SSet.horn.ι_ι i a ha) (op ⦋0⦌) |> fun h ↦
        ConcreteCategory.congr_hom h _).trans rfl
    have hv : ∀ a ha b, M.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ b).op (f a ha) =
        u.app (op ⦋0⦌) (e a ha b) := fun a ha b ↦
      map_yonedaEquiv (SSet.horn.ι i a ha ≫ u) (SimplexCategory.const ⦋0⦌ ⦋n⦌ b)
    have hd : ∀ a b, M.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ b).op (M.δ a s) =
        M.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (a.succAbove b)).op s := fun a b ↦ by
      rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
      rfl
    have heq : e k hk c = e k₀ hk₀ c₀ := Subtype.ext (by rw [he, he, hc, hc₀])
    refine ((hd k c).trans (Eq.trans ?_ (hd k₀ c₀).symm)).trans ?_
    · rw [hc, hc₀]
    · rw [show M.δ k₀ s = f k₀ hk₀ from hs, hv, hv, heq]
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans hsq

include hp'

/-- A square of coverings that is bijective on the fibres over vertices is a pullback. -/
theorem isPullback {φ : M ⟶ M'} {f : Z ⟶ Z'} (w : φ ≫ p' = p ≫ f)
    (h : ∀ (z : Z _⦋0⦌) (x : M' _⦋0⦌), p'.app _ x = f.app _ z →
      ∃! s, p.app _ s = z ∧ φ.app _ s = x) :
    IsPullback φ p p' f := by
  have hw : ∀ d s, p'.app d (φ.app d s) = f.app d (p.app d s) := fun d s ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app w d) s
  refine IsPullback.of_forall_isPullback_app fun d ↦ ?_
  let θ : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app w d, fun s t hst ↦ hp.eq_of_map θ hst.2 ?_, fun x z hxz ↦ ?_⟩
  · refine (h (p.app _ (M.map θ t)) (φ.app _ (M.map θ t)) (hw _ _)).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hst.2]
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hst.1]
  · obtain ⟨s₀, ⟨hs₀, hs₀'⟩, -⟩ := h (Z.map θ z) (M'.map θ x) (by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxz])
    obtain ⟨s, ⟨hs, hsθ⟩, -⟩ := hp θ z s₀ hs₀
    refine ⟨s, hp'.eq_of_map θ ((hw d s).trans ((congrArg _ hs).trans hxz.symm)) ?_, hs⟩
    rw [← NatTrans.naturality_apply, hsθ, hs₀']

omit hp hp'

end IsCovering

end BraidedDualizability.FramedPart
