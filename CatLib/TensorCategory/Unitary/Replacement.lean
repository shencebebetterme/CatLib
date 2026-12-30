/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:47:23 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.QuasiInverse

/-! # Unitarizing a given tensor functor

The structure on a replacement is transported along the comparison.
Precomposition and postcomposition by unitary tensor equivalences
preserve and reflect the existence of such a replacement.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory Functor Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [DaggerCategory C] [DaggerCategory D] [DaggerCategory E]

/-- Existence of a unitary functor with a monoidal isomorphism
from the specified tensor functor. -/
def IsUnitarizable (F : C ⥤ D) [F.Monoidal] : Prop :=
  ∃ (G : C ⥤ D) (i : F ≅ G), letI := transport i
    IsUnitary G

variable {F : C ⥤ D} {G : D ⥤ E} [F.Monoidal] [G.Monoidal]

theorem isUnitarizable_iff :
    IsUnitarizable F ↔ ∃ (H : C ⥤ D) (_ : H.Monoidal) (i : F ≅ H),
      i.hom.IsMonoidal ∧ IsUnitary H := by
  constructor
  · rintro ⟨H,i,u⟩
    exact ⟨H,transport i,i,natTransIsMonoidal_of_transport i,u⟩
  · rintro ⟨H,m,i,t,u⟩
    refine ⟨H,i,?_⟩
    rw [transport_eq i]
    exact u

theorem IsUnitary.isUnitarizable (u : IsUnitary F) : IsUnitarizable F :=
  isUnitarizable_iff.mpr ⟨F,_,Iso.refl _,inferInstanceAs (NatTrans.IsMonoidal (𝟙 F)),u⟩

theorem IsUnitarizable.of_iso {F' : C ⥤ D} [F'.Monoidal] (u : IsUnitarizable F)
    (i : F ≅ F') [i.hom.IsMonoidal] : IsUnitarizable F' := by
  obtain ⟨H,m,j,t,v⟩ := isUnitarizable_iff.mp u
  refine isUnitarizable_iff.mpr ⟨H,m,i.symm ≪≫ j,?_,v⟩
  simp only [Iso.trans_hom,Iso.symm_hom]
  infer_instance

theorem IsUnitarizable.comp (u : IsUnitarizable F) (v : IsUnitarizable G) :
    IsUnitarizable (F ⋙ G) := by
  obtain ⟨A,a,i,t,p⟩ := isUnitarizable_iff.mp u
  obtain ⟨B,b,j,s,q⟩ := isUnitarizable_iff.mp v
  refine isUnitarizable_iff.mpr
    ⟨A ⋙ B,_,isoWhiskerRight i G ≪≫ isoWhiskerLeft A j,?_,p.comp q⟩
  simp only [Iso.trans_hom,isoWhiskerRight_hom,isoWhiskerLeft_hom]
  infer_instance

/-- A unitarizable section suffices to descend along precomposition. -/
theorem IsUnitarizable.of_precomp {R : D ⥤ C} [R.Monoidal] (h : IsUnitarizable (F ⋙ G))
    (r : IsUnitarizable R) (v : R ⋙ F ≅ 𝟭 D) [v.hom.IsMonoidal] : IsUnitarizable G := by
  let i := (Functor.associator R F G).symm ≪≫ isoWhiskerRight v G ≪≫ G.leftUnitor
  have : i.hom.IsMonoidal := by
    simp only [i,Iso.trans_hom,Iso.symm_hom,isoWhiskerRight_hom]
    infer_instance
  exact (r.comp h).of_iso i

/-- For postcomposition use a unitarizable retraction. -/
theorem IsUnitarizable.of_postcomp {R : E ⥤ D} [R.Monoidal] (h : IsUnitarizable (F ⋙ G))
    (r : IsUnitarizable R) (v : G ⋙ R ≅ 𝟭 D) [v.hom.IsMonoidal] : IsUnitarizable F := by
  let i := Functor.associator F G R ≪≫ isoWhiskerLeft F v ≪≫ F.rightUnitor
  have : i.hom.IsMonoidal := by
    simp only [i,Iso.trans_hom,isoWhiskerLeft_hom]
    infer_instance
  exact (h.comp r).of_iso i

end

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [DaggerCategory C] [Preadditive D] [Linear ℂ D] [CStarCategory D]
    [UnitaryMonoidalCategory D] [DaggerCategory E]
    {F : C ⥤ D} [F.Monoidal] [F.IsEquivalence]

theorem IsUnitary.precomp_iff (u : IsUnitary F) (G : D ⥤ E) [G.Monoidal] :
    IsUnitarizable (F ⋙ G) ↔ IsUnitarizable G := by
  obtain ⟨R,m,_,v,r,_,t,_⟩ := u.quasiInverse
  exact ⟨fun h => h.of_precomp r.isUnitarizable v,u.isUnitarizable.comp⟩

theorem IsUnitary.postcomp_iff (u : IsUnitary F) (G : E ⥤ C) [G.Monoidal] :
    IsUnitarizable (G ⋙ F) ↔ IsUnitarizable G := by
  obtain ⟨R,m,v,_,r,t,_⟩ := u.quasiInverse
  have : v.symm.hom.IsMonoidal := inferInstanceAs v.inv.IsMonoidal
  exact ⟨fun h => h.of_postcomp r.isUnitarizable v.symm,fun h => h.comp u.isUnitarizable⟩

end
end CatLib.Unitary
