/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:41:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactModuleConverse
public import CatLib.CategoryTheory.Abelian.EssentialImageCovers
public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition

/-! # Recognition of abelian equivalences on simples and their covers -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem IsProjectiveCover.post {C : Type*} [Category* C] {P X Y : C} {p : P ⟶ X}
    (h : IsProjectiveCover p) (e : X ≅ Y) : IsProjectiveCover (p ≫ e.hom) := by
  let := h.epi
  refine ⟨h.projective,inferInstance,fun q a b => ?_⟩
  obtain ⟨t,ht,u⟩ := h.factors (q ≫ e.inv) a inferInstance
  exact ⟨t,ht,by rw [← Category.assoc,u,Category.assoc,e.inv_hom_id,Category.comp_id]⟩

namespace SimpleProjectiveCovers
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D] [LocallyFinite k C] [LocallyFinite k D]
    (P : SimpleProjectiveCovers C) (Q : SimpleProjectiveCovers D)
    (F : C ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [Linear k D] [IsAlgClosed k] [LocallyFinite k D] [F.Linear k] [PreservesFiniteLimits F] in
include k in
theorem full_of_cover_maps [F.Faithful]
    (lift : ∀ i Y, Function.Surjective (F.map : (P.obj i ⟶ Y) → _)) : F.Full := by
  constructor
  intro X Y f
  have pres : ∃ A : ProjectivePresentation X,
      Function.Surjective (F.map : (A.p ⟶ Y) → _) := by
    obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
    clear f
    induction s with
    | zero z =>
      exact ⟨{ p := _, projective := z.projective, f := 𝟙 _ },
        fun g => ⟨0,(F.map_isZero z).eq_of_src _ g⟩⟩
    | snoc S ex simple _ ih =>
      obtain ⟨A,ha⟩ := ih
      let i := SimpleClass.of S.X₃
      let := (P.isCover i).epi
      let R : ProjectivePresentation S.X₃ :=
        { p := P.obj i, f := P.π i ≫ (SimpleClass.repOfIso S.X₃).hom }
      refine ⟨presentationOfShortExact S ex A R,fun g => ?_⟩
      change F.obj (A.p ⊞ P.obj i) ⟶ F.obj Y at g
      obtain ⟨a,ea⟩ := ha (F.map biprod.inl ≫ g)
      obtain ⟨b,eb⟩ := lift i Y (F.map biprod.inr ≫ g)
      refine ⟨biprod.fst ≫ a + biprod.snd ≫ b,?_⟩
      rw [F.map_add,F.map_comp,F.map_comp,ea,eb,← Category.assoc,← Category.assoc,
        ← Preadditive.add_comp,← F.map_comp,← F.map_comp,← F.map_add,biprod.total]
      erw [F.map_id,Category.id_comp]
  obtain ⟨A,ha⟩ := pres
  obtain ⟨g,hg⟩ := ha (F.map A.f ≫ f)
  have z : kernel.ι A.f ≫ g = 0 := by
    apply F.map_injective
    rw [F.map_comp,hg,← Category.assoc,← F.map_comp,kernel.condition,F.map_zero,zero_comp,F.map_zero]
  exact ⟨Abelian.epiDesc A.f g z,(cancel_epi (F.map A.f)).mp
    (by rw [← F.map_comp,Abelian.comp_epiDesc,hg])⟩

include k in
/-- An exact linear functor matching simples and their projective covers
up to isomorphism is an equivalence. No compatibility of the chosen
isomorphisms with the cover projections is needed. -/
theorem equivalence_of_matching (e : SimpleClass C ≃ SimpleClass D)
    (s : ∀ i : SimpleClass C, Nonempty (F.obj i.rep ≅ (e i).rep))
    (p : ∀ i, Nonempty (F.obj (P.obj i) ≅ Q.obj (e i))) : F.IsEquivalence := by
  let : F.Faithful := faithful_of_detects_zero F fun X z => by
    by_contra nz
    obtain ⟨i,u,ep⟩ := (LocallyFinite.finite_length (k := k) X).exists_epi_simple nz
    exact Simple.not_isZero (e i).rep ((IsZero.of_epi (F.map u) z).of_iso (s i).some.symm)
  let : F.Full := by
    apply P.full_of_cover_maps k F
    intro i Y
    let := Projective.of_iso (p i).some.symm (Q.projective (e i))
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := F.mapLinearMap k (X := P.obj i) (Y := Y)) ?_).mp F.map_injective
    obtain ⟨t⟩ := LocallyFinite.finite_length (k := k) Y
    induction t with
    | zero z =>
      let : Subsingleton (P.obj i ⟶ _) := ⟨z.eq_of_tgt⟩
      let : Subsingleton (F.obj (P.obj i) ⟶ _) := ⟨(F.map_isZero z).eq_of_tgt⟩
      rw [Module.finrank_zero_of_subsingleton,Module.finrank_zero_of_subsingleton]
    | snoc S ex simple _ ih =>
      erw [finrank_projectiveHom_shortExact k _ S ex,
        finrank_projectiveHom_shortExact k (F.obj (P.obj i)) (S.map F) (ex.map_of_exact F),ih]
      congr 1
      let j := SimpleClass.of S.X₃
      let v := SimpleClass.repOfIso S.X₃
      change Module.finrank k (P.obj i ⟶ S.X₃) =
        Module.finrank k (F.obj (P.obj i) ⟶ F.obj S.X₃)
      rw [(Linear.homCongr k (Iso.refl _) v.symm).finrank_eq,
        (Linear.homCongr k (p i).some ((F.mapIso v).symm ≪≫ (s j).some)).finrank_eq,
        P.finrank_hom_rep k (split_of_isAlgClosed _ k),
        Q.finrank_hom_rep k (split_of_isAlgClosed _ k),Equiv.apply_eq_iff_eq]
  let : F.EssSurj := by
    apply Q.essSurj_of_mem_essImage k F
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨_,p i⟩
  exact {}

end SimpleProjectiveCovers
end CatLib
