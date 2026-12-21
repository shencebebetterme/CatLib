/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:23:11 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Classification
public import CatLib.FusionCategory.Pointed.Marked.Orthogonal

/-! # Metric coordinates in the ambient Deligne product of marked extensions -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraidedFusion
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {C D E : PointedBraidedFusion k}
attribute [local instance] asBraided
attribute [local instance] Abelian.hasFiniteBiproducts
variable [IsAlgClosed k]
variable [CharZero k] {B : Type u} [CommGroup B] [Finite B]
open Witt
abbrev pointed (Z : Witt.Model k) (h : IsPointedTensorCategory (C := Z.C)) :
    PointedBraidedFusion k where
  carrier := Z.C
  fusion := PointedFusionCategory.ofExisting k Z.C h
  braiding := inferInstanceAs (BraidedCategory Z.C)

namespace Base
variable {S : Base k B} (X Y : S.Extension)

abbrev Extension.model : Witt.Model k := Witt.ofCategory k X.C.carrier X.nd

theorem Extension.dimension :
    fusionGlobalFPDim (C := X.model.C) k = (Nat.card B : ℝ)^2 := by
  have d := (pointed_iff_card_units k).mp
    (inferInstance : PointedTensorCategory k X.C.carrier).pointed
  have s := (S.dimension_iff X.i X.nd).mp X.centralizer
  exact d.symm.trans (by rw [s,Nat.cast_pow])

variable {X Y} {Z : Witt.Model k} (p : Witt.Product X.model Y.model Z)
  {T W : LagrangianExtension k B}

include p in
theorem pair_dimension :
    fusionGlobalFPDim (C := Z.C) k = (Nat.card B : ℝ)^2 * (Nat.card B : ℝ)^2 := by
  rw [← p.globalFPDim,X.dimension,Y.dimension]

theorem pair_labels (a : Presents X T) (b : Presents Y W) :
    IsPointedTensorCategory (C := Z.C) ∧
      ∃ e : T.E × W.E ≃* (Skeleton Z.C)ˣ,
        (∀ x, raw k Z.C (e x) = T.form.q x.1 * W.form.q x.2) ∧
        ∀ χ ψ, e (T.mark χ,W.mark ψ) = p.pairMap (X.chars χ,Y.chars ψ) := by
  obtain ⟨i,hi,ai⟩ := a
  obtain ⟨j,hj,aj⟩ := b
  let w := p.pairMap.comp (i.prodCongr j).toMonoidHom
  have h (x : T.E × W.E) : raw k Z.C (w x) = (orthogonal T.form W.form).q x :=
    (p.pairValue (i x.1) (j x.2)).trans (congrArg₂ (· * ·) (hi _) (hj _))
  have d : fusionGlobalFPDim (C := Z.C) k = Nat.card (T.E × W.E) := by
    rw [pair_dimension p,Nat.card_prod,T.size,W.size,Nat.cast_mul,Nat.cast_pow]
  obtain ⟨pt,e,q,r⟩ := recognize (orthogonal T.form W.form)
    (orthogonal_metric _ _ T.metric W.metric) (MonoidHom.id _) Function.surjective_id w h d
  refine ⟨pt,e,q,fun χ ψ => (r (T.mark χ,W.mark ψ)).trans ?_⟩
  change p.pairMap (i (T.mark χ),j (W.mark ψ)) = _
  rw [ai,aj]

def antiMap : (B →* kˣ) →* (Skeleton Z.C)ˣ :=
  p.pairMap.comp (X.chars.prod Y.chars⁻¹)

theorem exists_anti :
    ∃ L : LinearBraidedEmbedding k S.P.carrier Z.C,
      ∀ χ, Units.map (Skeleton.monoidHom L.F) (S.label χ) = antiMap p χ := by
  obtain ⟨T,a⟩ := X.presentation
  obtain ⟨W,b⟩ := Y.presentation
  obtain ⟨pt,e,q,r⟩ := pair_labels p a b
  let d : S.P.U →* (pointed Z pt).U := (antiMap p).comp S.label.symm.toMonoidHom
  have eq (χ : B →* kˣ) : d (S.label χ) = e (T.mark χ,W.mark χ⁻¹) := by
    rw [r,show d (S.label χ) = antiMap p χ from congrArg (antiMap p) (S.label.symm_apply_apply χ)]
    exact congrArg (fun z => p.pairMap (X.chars χ,z)) (map_inv Y.chars χ).symm
  have inj : Function.Injective d := by
    intro x y h
    obtain ⟨χ,rfl⟩ := S.label.surjective x
    obtain ⟨ψ,rfl⟩ := S.label.surjective y
    rw [eq,eq] at h
    exact congrArg S.label (T.mark_injective (congrArg Prod.fst (e.injective h)))
  have val (x : S.P.U) : scalar (pointed Z pt) (d x) = scalar S.P x := by
    obtain ⟨χ,rfl⟩ := S.label.surjective x
    rw [eq,S.trivial]
    refine (q _).trans ?_
    exact (congrArg₂ (· * ·) (T.isotropic _ (T.mark_degree χ))
      (W.isotropic _ (W.mark_degree χ⁻¹))).trans (one_mul _)
  obtain ⟨L,t⟩ := exists_embedding (C := S.P) (D := pointed Z pt) d val inj
  exact ⟨L,fun χ => (DFunLike.congr_fun t (S.label χ)).trans
    (congrArg (antiMap p) (S.label.symm_apply_apply χ))⟩

end Base
end CatLib.PointedBraidedFusion
