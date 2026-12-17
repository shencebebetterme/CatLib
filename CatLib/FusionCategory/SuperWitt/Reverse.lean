/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:03:00 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Presentation
public import CatLib.FusionCategory.Witt.Condensation

/-! # Braiding reversal in the super-Witt group

For a slightly degenerate category `C`, the two standard sections
`C → Z(C) ← Cʳᵉᵛ` land in the relative center `Z_{sVec}(C)`. They
are complementary there and the specified symmetric center is
transparent in the relative center. Thus `[Cʳᵉᵛ] = −[C]`.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory Functor.LaxMonoidal FusionCenter
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [CharZero k] (X : Model k)

/-- The inverse crossing `c(Y,X)⁻¹` restricts to the same symmetry on `sVec`. -/
abbrev Model.reverse : Model k := by
  let F := X.base.F
  have w (V W : SVec k) : μ F V W ≫ F.map (β_ V W).hom =
      (β_ (F.obj W) (F.obj V)).inv ≫ μ F W V := by
    rw [Functor.LaxBraided.braided,
      (centralizes_iff_braiding _ _).mp ((X.base.transparent _).mp (F.obj_mem_essImage V) (F.obj W))]
  have tr (W : X.C) := X.base.transparent W
  have t (V W : X.C) := centralizes_reverse_iff V W
  let mon : F.Monoidal := inferInstanceAs X.base.F.Monoidal
  let ff : F.FullyFaithful := X.base.ff
  let add : F.Additive := X.base.additive
  let lin : F.Linear k := X.base.linear
  letI := reverseBraiding X.C
  exact { C := X.C
          fusion := BraidedFusionCategory.ofExisting k X.C
          base := { F := F, ff := ff, additive := add, linear := lin, braided := { mon with braided := w }
                    transparent := fun W => (tr W).trans (forall_congr' fun V => (t W V).symm) } }

/-- The positive section `X ↦ (X,c(X,−))` as a linear braided embedding. -/
abbrev Model.positive : LinearBraidedEmbedding k X.C (Center X.C) where
  F := Center.ofBraided X.C
  ff := centerOfBraidedFullyFaithful
  additive := ⟨by intros; apply Center.ext; rfl⟩
  linear := ⟨by intros; apply Center.ext; rfl⟩

/-- The negative section `X ↦ (X,c(−,X)⁻¹)` as a linear braided embedding. -/
abbrev Model.negative : LinearBraidedEmbedding k X.reverse.C (Center X.C) where
  F := reverseBraided (A := X.C)
  ff := @centerOfBraidedFullyFaithful X.C _ _ (reverseBraiding X.C)
  additive := ⟨by intros; apply Center.ext; rfl⟩
  linear := ⟨by intros; apply Center.ext; rfl⟩

/-- The central action of `sVec` on `X` obtained from its Müger center. -/
abbrev Model.toOver : Over k X.C where
  j := X.base.toLinearBraidedEmbedding.trans X.positive
  faithfulUnderlying := X.base.ff

variable [IsAlgClosed k]

/-- The relative decomposition `Z_{sVec}(X) = X ⊠_{sVec} Xʳᵉᵛ`. -/
def Model.centerProduct : Product X X.reverse X.toOver.center := by
  letI := FusionCategory.center k X.C
  letI := BraidedFusionCategory.ofExisting k (Center X.C)
  letI := FiniteAbelianCategory.finite_simples (C := Center X.C) (k := k)
  letI := Fintype.ofFinite (SimpleClass (Center X.C))
  let j := X.toOver.j
  let S := Complement.sub j
  have pos (V : X.C) : S.property (X.positive.F.obj V) :=
    (Complement.mem j _).mpr fun W =>
      (X.positive.centralizes V _).mpr (((X.base.transparent _).mp (X.base.F.obj_mem_essImage W) V).symm)
  have neg (V : X.reverse.C) : S.property (X.negative.F.obj V) :=
    (Complement.mem j _).mpr fun W =>
      ((reverse_essImage_iff _).mp (X.negative.F.obj_mem_essImage V) (X.base.F.obj W)).symm
  let L := X.positive.restrict S.property pos
  let R := X.negative.restrict S.property neg
  refine { left := L, right := R, centralizer := ?_, base_transparent := ?_ }
  · intro W
    change R.F.essImage W ↔ ∀ V, Centralizes (L.F.obj V) W
    rw [show R.F.essImage W ↔ X.negative.F.essImage W.obj from
      X.negative.restrict_essImage S.property neg W]
    exact (reverse_essImage_iff W.obj).trans
      (forall_congr' fun V => centralizes_map_iff S.property.ι (L.F.obj V) W)
  · intro V W
    exact (centralizes_map_iff S.property.ι (L.F.obj (X.base.F.obj V)) W).mp
      (((Complement.mem j W.obj).mp W.property V).symm)

/-- Braiding reversal is additive inversion in the super-Witt group. -/
@[simp] theorem reverse_class : classOf X.reverse = -classOf X :=
  eq_neg_of_add_eq_zero_right (X.centerProduct.add.trans (center_zero X.toOver))

end CatLib.SuperWitt
