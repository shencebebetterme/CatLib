/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:25:09 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.CenterProduct
public import CatLib.FusionCategory.SuperWitt.BaseChange
public import CatLib.FusionCategory.SuperWitt.Reverse
public import CatLib.FusionCategory.Witt.Regroup

/-! # Drinfeld centers after scalar extension

The positive embedding `sVec → Z(sVec)` is its own centralizer. Thus the
centralizer of that copy of `sVec` in `Z(A ⊠ sVec) ≃ Z(A) ⊠ Z(sVec)` is
`Z(A) ⊠ sVec`. The forgetful composite is the unit slice of the original
Deligne product, giving a genuine fusion category over `sVec`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter DeligneTensorProduct
universe u
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding centerRigid
set_option backward.isDefEq.respectTransparency false

/-- The positive section of a symmetric category is self-centralizing
in its Drinfeld center. -/
theorem FusionCenter.symmetric_essImage_iff {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] (Z : Center C) :
    (Center.ofBraided C).essImage Z ↔ ∀ V, Centralizes ((Center.ofBraided C).obj V) Z := by
  constructor
  · rintro ⟨W,⟨e⟩⟩ V
    have h : Centralizes ((Center.ofBraided C).obj V) ((Center.ofBraided C).obj W) :=
      Center.ext _ _ (SymmetricCategory.symmetry V W)
    exact h.of_mono_right e.inv
  · intro h
    let f : (Center.ofBraided C).obj Z.1 ⟶ Z :=
      ⟨𝟙 _, fun V => by
        rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
        exact ((centralizes_positive_iff Z V).mp (h V).symm).trans
          ((centralizes_iff_braiding Z.1 V).mp (SymmetricCategory.symmetry Z.1 V)).symm⟩
    let : IsIso f.f := inferInstanceAs (IsIso (𝟙 Z.1))
    exact ⟨Z.1,⟨Center.isoMk f⟩⟩

namespace SuperWitt
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y U : Witt.Model k}

/-- If `sVec ↪ Y` is self-centralizing and `U = X ⊠ Y`, its centralizer
inside `U` is braided equivalent to `X ⊠ sVec`. -/
def complementEquivalence [Fintype (SimpleClass U.C)] (p : Witt.Product X Y U)
    (j : LinearBraidedEmbedding k (SVec k) Y.C)
    (self : ∀ W, j.F.essImage W ↔ ∀ V, Centralizes (j.F.obj V) W) :
    LinearBraidedEquivalence k X.tensorSVec.C (Complement.model (j.trans p.rightEmbedding) U.nd).C := by
  let q := j.trans p.rightEmbedding
  let S := Complement.sub q
  have h (V : X.C) : S.property (p.F.obj V) := (Complement.mem q _).mpr fun W =>
    (p.centralizer _).mp (p.G.obj_mem_essImage (j.F.obj W)) V
  let a := p.leftEmbedding.restrict S.property h
  apply baseChangeEquivalence (X := X) (Z := Complement.model q U.nd) a
  intro W
  change (q.restrict S.property (Complement.contains q)).F.essImage W ↔ _
  rw [q.restrict_essImage]
  constructor
  · rintro ⟨V,⟨e⟩⟩ T
    exact (centralizes_map_iff S.property.ι (a.F.obj T) W).mp
      (((Complement.mem q _).mp (h T) V).of_mono_right e.inv)
  · intro w
    obtain ⟨B,⟨e⟩⟩ := (p.centralizer W.obj).mpr fun T =>
      (centralizes_map_iff S.property.ι (a.F.obj T) W).mpr (w T)
    have t : j.F.essImage B := (self B).mpr fun V =>
      (p.rightEmbedding.centralizes _ _).mp
        ((((Complement.mem q _).mp W.property V).symm).of_mono_right e.hom)
    obtain ⟨V,⟨i⟩⟩ := t
    exact ⟨V,⟨p.G.mapIso i ≪≫ e⟩⟩

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  (A : Type (u+1)) [Category.{u} A] [FusionCategory k A]

/-- The central `sVec`-action on `A ⊠ sVec`, with underlying functor
`V ↦ 𝟙 ⊠ V`. -/
abbrev scalarOver : Over k (FusionProduct k A (SVec k)) where
  j := (sVec k).positive.trans (Witt.centerTensorProduct k A (SVec k)).rightEmbedding
  faithfulUnderlying := rightFullyFaithful k A (SVec k)

/-- The ordinary center with scalars extended to `sVec` is an actual
relative center, `Z(A) ⊠ sVec ≃ᵇʳ Z_{sVec}(A ⊠ sVec)`. -/
def baseChangeCenterEquivalence :
    LinearBraidedEquivalence k (Witt.center k A).tensorSVec.C (scalarOver k A).center.C := by
  letI := FusionCategory.center k (FusionProduct k A (SVec k))
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := Center (FusionProduct k A (SVec k)))
  letI := Fintype.ofFinite (SimpleClass (Center (FusionProduct k A (SVec k))))
  exact complementEquivalence (Witt.centerTensorProduct k A (SVec k)) (sVec k).positive
    (symmetric_essImage_iff (C := SVec k))

/-- Ordinary centers map to zero in the super-Witt group. -/
theorem baseChange_center : classOf (Witt.center k A).tensorSVec = 0 :=
  (of_equivalence (X := (Witt.center k A).tensorSVec) (Y := (scalarOver k A).center)
    (baseChangeCenterEquivalence k A)).trans (center_zero (scalarOver k A))

end SuperWitt
end CatLib
