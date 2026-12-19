/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:08:46 +08:00
-/
module

public import CatLib.FusionCategory.Center.BraidedSection
public import CatLib.FusionCategory.Center.RestrictionHom

/-! # The stabilizer element constructed from negative induction -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Category Functor.LaxMonoidal
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C]
local notation "P" => Center.ofBraided C
local notation "N" => reverseBraided (A := C)
local notation "U" => Center.forget D

variable (J : Center C ⥤ Center D) [J.Monoidal]
  (rev : ∀ Z W, μ J Z W ≫ J.map (β_ Z W).hom =
    (β_ (J.obj W) (J.obj Z)).inv ≫ μ J W Z)
local notation "K" => ((N) ⋙ J) ⋙ U
local notation "E" => exchange C

theorem forget_induced_negative (L : C ⥤ D) [L.Monoidal] [L.IsEquivalence] :
    MonoidallyIsomorphic (((N) ⋙ mapEquivalence L) ⋙ U) L := by
  let i : ((N) ⋙ mapEquivalence L) ⋙ U ≅ L := NatIso.ofComponents (fun X => Iso.refl _)
    fun f => (comp_id (L.map f)).trans (id_comp _).symm
  refine ⟨i,isMonoidal_of_tensor i.hom fun X Y => ?_⟩
  change (𝟙 _ ≫ (𝟙 _ ≫ μ L X Y) ≫ L.map (𝟙 _)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ L X Y
  simp

variable {k : Type*} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [J.Additive] [J.Linear k] [J.IsEquivalence]

open MonoidallyIsomorphic
include rev in
/-- Normalize a reverse-braided equivalence by the induced functor of its
negative induction. The result acts trivially on the positive section. -/
theorem induction_symmetry [Functor.IsEquivalence (K)] :
    ∃ H : LinearBraidedEquivalence k (Center C) (Center C),
      of H ∈ trivialOn k (P) ∧ MonoidallyIsomorphic
        (H.equiv.functor ⋙ mapEquivalence (K)) ((E) ⋙ J) := by
  let : (N).Additive := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (N).Linear k := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : ((E) ⋙ J).Braided := compose_reversing J (E) exchange_inv rev
  let A : LinearBraidedEquivalence k (Center C) (Center D) := {
    equiv := ((E) ⋙ J).asEquivalence
    braided := show ((E) ⋙ J).Braided from inferInstance
    additive := show ((E) ⋙ J).Additive from inferInstance
    linear := show ((E) ⋙ J).Linear k from inferInstance }
  let B := linearMapEquivalence (k := k) (K)
  let H := A.trans B.symm
  have w : MonoidallyIsomorphic (H.equiv.functor ⋙ mapEquivalence (K)) ((E) ⋙ J) := by
    let : A.equiv.functor.Monoidal := A.braided.toMonoidal
    let := B.equiv.inverseMonoidal
    exact (MonoidallyIsomorphic.assoc A.equiv.functor B.equiv.inverse B.equiv.functor).trans <|
      ((counit B.equiv).whiskerLeft _).trans (rightUnitor _)
  refine ⟨H,(mem_trivialOn k (P) H).mpr ?_,w⟩
  exact MonoidallyIsomorphic.cancel (mapEquivalence (K)) <|
    (MonoidallyIsomorphic.assoc _ _ _).trans <| (w.whiskerLeft _).trans <|
    (MonoidallyIsomorphic.assoc _ _ _).symm.trans <|
    (exchange_positive.whiskerRight _).trans (negative_section J rev).symm


omit [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [J.Additive] [J.Linear k] [J.IsEquivalence] in
/-- Computing (57) on the normalized action gives precisely the monoidal
comparison of (23). For this computation the exchange uses a balancing twist. -/
theorem induction_symmetry_boundary [Functor.IsEquivalence (K)] (t : BraidingTwist C)
    (H : LinearBraidedEquivalence k (Center C) (Center C)) (h : of H ∈ trivialOn k (P))
    (w : MonoidallyIsomorphic (H.equiv.functor ⋙ mapEquivalence (K)) ((E) ⋙ J))
    (S : LinearBraidedEquivalence k C C) :
    MonoidallyIsomorphic ((P) ⋙ J ⋙ U) (S.equiv.functor ⋙ N ⋙ J ⋙ U) ↔
      of S = restrictionHom k C ⟨of H,h⟩ := by
  let m : trivialOn k (P) := ⟨of H,h⟩
  obtain ⟨G,T,e,f,r⟩ := restricts_negative m
  have b : MonoidallyIsomorphic ((N) ⋙ H.equiv.functor) (T.equiv.functor ⋙ N) :=
    (restricts_of_iff _ H T).mp ⟨G,T,e,rfl,r⟩
  have j : MonoidallyIsomorphic ((P) ⋙ J) (T.equiv.functor ⋙ (N) ⋙ mapEquivalence (K)) :=
    ((exchange_negative t).symm.whiskerRight J).trans <|
      (MonoidallyIsomorphic.assoc _ _ _).trans <| (w.symm.whiskerLeft _).trans <|
      (MonoidallyIsomorphic.assoc _ _ _).symm.trans <|
      (b.whiskerRight _).trans (MonoidallyIsomorphic.assoc _ _ _)
  have a : MonoidallyIsomorphic ((P) ⋙ J ⋙ U) (T.equiv.functor ⋙ K) :=
    (MonoidallyIsomorphic.assoc _ _ _).symm.trans <| (j.whiskerRight _).trans <|
      (MonoidallyIsomorphic.assoc _ _ _).trans ((forget_induced_negative (K)).whiskerLeft _)
  change _ ↔ of S = restrictionHom k C m
  rw [← f,of_eq_iff]
  have z := MonoidallyIsomorphic.assoc (N) J (U)
  exact ⟨fun q => MonoidallyIsomorphic.cancel (K)
    ((z.whiskerLeft S.equiv.functor).trans (q.symm.trans a)),
    fun q => a.trans (((show MonoidallyIsomorphic S.equiv.functor T.equiv.functor from q).symm.whiskerRight
      (K)).trans (z.whiskerLeft _))⟩


/-- Without a twist, forgetting tensor constraints still identifies the sections. -/
def exchange_negative_iso (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    Center.ofBraided C ≅ reverseBraided (A := C) ⋙ exchange C := by
  let e (X : C) : (Center.ofBraided C).obj X ≅ (exchange C).obj (reverseBraided.obj X) :=
    @Center.isoMk _ _ _ _ _ ⟨𝟙 _,by
      intro Y
      rw [id_whiskerRight,whiskerLeft_id,id_comp,comp_id,exchange_crossing]
      change (β_ X Y).hom ≫ (β_ Y X).hom ≫ (β_ Y X).inv = (β_ X Y).hom
      rw [Iso.hom_inv_id,comp_id]⟩ (inferInstance : IsIso (𝟙 _))
  exact NatIso.ofComponents e fun f => Center.ext _ _ ((comp_id f).trans (id_comp _).symm)

include rev k in
/-- Invertibility of either induction implies invertibility of the other. -/
theorem positive_of_negative [Functor.IsEquivalence (K)] :
    Functor.IsEquivalence ((P) ⋙ J ⋙ U) := by
  obtain ⟨H,h,⟨w,_⟩⟩ := induction_symmetry (k := k) J rev
  obtain ⟨T,⟨r,_⟩⟩ := exists_negative H h
  let Q := mapEquivalence (K)
  let i := (forget_induced_negative (K)).choose
  let a : (P) ⋙ J ⋙ U ≅ T.equiv.functor ⋙ (K) :=
    Functor.isoWhiskerRight (exchange_negative_iso C) (J ⋙ U) ≪≫
      Functor.isoWhiskerLeft (N) (Functor.isoWhiskerRight w.symm (U)) ≪≫
      Functor.isoWhiskerRight r (Q ⋙ U) ≪≫ Functor.isoWhiskerLeft T.equiv.functor i
  exact Functor.isEquivalence_of_iso a.symm

include rev k in
theorem induction_equivalence_iff :
    Functor.IsEquivalence ((P) ⋙ J ⋙ U) ↔ Functor.IsEquivalence ((N) ⋙ J ⋙ U) := by
  constructor
  · intro a
    let := reverseBraiding C
    let : Functor.IsEquivalence (K) := a
    exact positive_of_negative (k := k) J rev
  · intro a
    let : Functor.IsEquivalence (K) := a
    exact positive_of_negative (k := k) J rev

end CatLib.FusionCenter
