/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:30:31 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.FieldTransport
public import CatLib.FusionCategory.Witt.Products
public import CatLib.FusionCategory.ModularExtension.Relative.Legs

/-!
# Superization in arbitrary Deligne product presentations

The right leg of a concrete product can be required to be the specified
fermionic center, up to monoidal isomorphism. Any braided Deligne product
of the two factors computes the same super-Witt class.

Part of quantum-topology 4934c65, R0765, copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Witt.Model k) (P : Model k)

/-- A nondegenerate factor with half the dimension supplies the
prescribed fermionic Deligne product. -/
theorem exists_superization_of_dimension (i : LinearBraidedEmbedding k X.C P.C)
    (d : fusionGlobalFPDim (C:=P.C) k = fusionGlobalFPDim (C:=X.C) k * 2) :
    ∃ (T : X.C × SVec k ⥤ P.C) (_ : T.Monoidal),
      IsDeligneProduct k T ∧ IsProdBraided T ∧
      ∃ e : P.base.F ≅ sndFunctor T, NatTrans.IsMonoidal e.hom := by
  let := AdmitsFusion.ofExisting k X.C
  let := AdmitsFusion.ofExisting k (SVec k)
  let := AdmitsFusion.ofExisting k P.C
  let := P.base.ff.full
  let := P.base.ff.faithful
  have h := isDeligneProduct_of_FPdimCat_eq_mul_of_fullyFaithful k i.F P.base.F
    (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr X.nd)
    (fun U V => ((P.base.transparent _).mp (P.base.F.obj_mem_essImage V) (i.F.obj U)).symm)
    (by rw [d,SVec.globalFPDim])
  exact ⟨i.F.prod P.base.F ⋙ tensor P.C,inferInstance,h.1,h.2.1,
    FusionCategory.RelativeProduct.exists_sndFunctor_prod_tensor_iso i.F P.base.F⟩

/-- The concrete superization is a braided Deligne product with the specified right leg. -/
theorem exists_superization :
    ∃ (T : X.C × SVec k ⥤ X.tensorSVec.C) (_ : T.Monoidal),
      IsDeligneProduct k T ∧ IsProdBraided T ∧
      ∃ e : X.tensorSVec.base.F ≅ sndFunctor T, NatTrans.IsMonoidal e.hom :=
  exists_superization_of_dimension X X.tensorSVec X.tensorSVecInclusion X.tensorSVec_fpDim

/-- For a general target, no choice of identification of the right leg
with the distinguished center is needed for the class formula. -/
theorem baseChange_of_deligne (T : X.C × SVec k ⥤ P.C) [T.Monoidal]
    (h : IsDeligneProduct k T) (hb : IsProdBraided T) :
    baseChange k (Witt.classOf X) = classOf P := by
  let := AdmitsFusion.ofExisting k X.C
  let := AdmitsFusion.ofExisting k (SVec k)
  let := AdmitsFusion.ofExisting k P.C
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have := h.additive_fstFunctor
  have := h.linear_fstFunctor
  have := AdmitsTensor.simple_unit k P.C
  have := faithful_of_monoidal k (fstFunctor T) (id_nonzero (𝟙_ P.C))
  have := full_of_hasTrivialMugerCenter k (fstFunctor T)
    (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr X.nd)
    (AdmitsTensor.unit_scalars (k := k) (C := P.C)).2
  exact baseChange_eq_of_dimension
    { F := fstFunctor T, ff := Functor.FullyFaithful.ofFullyFaithful _ }
    (h.FPdimCat_eq_mul.trans (congrArg (_ * ·) (SVec.globalFPDim k)))

end CatLib.SuperWitt
