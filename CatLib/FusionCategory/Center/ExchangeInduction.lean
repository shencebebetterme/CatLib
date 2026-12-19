/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:26:16 +08:00
-/
module

public import CatLib.FusionCategory.Center.UndoExchange
public import CatLib.FusionCategory.Center.BraidedInduction

/-! # Recognizing induction from an exchanged center action -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open MonoidallyIsomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open MonoidalOpposite
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C]

local notation "O" => CenterOpposite.functor C
local notation "V" => unmopFunctor C
local notation "N" => reverseBraided (A := C)
local notation "A" => exchange C
local notation "P" => Center.ofBraided C
local notation "U" => Center.forget D

theorem forget_induced_positive (L : C ⥤ D) [L.Monoidal] [L.IsEquivalence] :
    MonoidallyIsomorphic (((P) ⋙ mapEquivalence L) ⋙ U) L := by
  let i : ((P) ⋙ mapEquivalence L) ⋙ U ≅ L := NatIso.ofComponents (fun X => Iso.refl _)
    fun f => (Category.comp_id (L.map f)).trans (Category.id_comp _).symm
  refine ⟨i,isMonoidal_of_tensor i.hom fun X Y => ?_⟩
  change (𝟙 _ ≫ (𝟙 _ ≫ μ L X Y) ≫ L.map (𝟙 _)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ L X Y
  simp


variable (J : Center C ⥤ Center D) [J.Monoidal]
    {H E : Center C ⥤ Center C} [H.Monoidal] [E.Monoidal]
local notation "K" => ((N) ⋙ J) ⋙ U

/-- The exchanged square determines negative induction on forgetting.
Only triviality along the positive section is required. -/
theorem recognize_induction (T : C ⥤ D) [T.Monoidal] [T.IsEquivalence]
    (h : MonoidallyIsomorphic ((P) ⋙ H) (P))
    (s : MonoidallyIsomorphic ((A) ⋙ J) (H ⋙ mapEquivalence T)) :
    MonoidallyIsomorphic (K) T := by
  have j : MonoidallyIsomorphic ((N) ⋙ J) ((P) ⋙ mapEquivalence T) :=
    (exchange_positive.symm.whiskerRight J).trans <| (assoc _ _ _).trans <|
    (s.whiskerLeft _).trans <| (assoc _ _ _).symm.trans (h.whiskerRight _)
  exact (j.whiskerRight _).trans (forget_induced_positive T)

local instance recognizeUnmop (B : Type*) [Category* B] [MonoidalCategory B] :
    (unmopFunctor B).IsEquivalence := inferInstanceAs (unmopEquiv B).functor.IsEquivalence

/-- Reinterpret a tensor equivalence out of the tensor reverse as an
ordinary tensor equivalence and compare the induced center maps. -/
theorem exchange_action (R : Cᴹᵒᵖ ⥤ D) [R.Monoidal] [R.IsEquivalence]
    (w : MonoidallyIsomorphic (((A) ⋙ E) ⋙ A) H)
    (b : MonoidallyIsomorphic J ((E ⋙ O) ⋙ mapEquivalence R)) :
    ∃ (T : C ⥤ D) (_ : T.Monoidal) (_ : T.IsEquivalence),
      MonoidallyIsomorphic ((V) ⋙ T) R ∧
      MonoidallyIsomorphic ((A) ⋙ J) (H ⋙ mapEquivalence T) := by
  let e := (V).asEquivalence
  let : e.functor.Monoidal := (inferInstance : (V).Monoidal)
  let := e.inverseMonoidal
  let T := e.inverse ⋙ R
  have l : MonoidallyIsomorphic (𝟭 _ ⋙ R) R :=
    ⟨R.leftUnitor,inferInstanceAs (NatTrans.IsMonoidal R.leftUnitor.hom)⟩
  have t : MonoidallyIsomorphic ((V) ⋙ T) R :=
    (assoc e.functor e.inverse R).symm.trans (((unit e).symm.whiskerRight _).trans l)
  refine ⟨T,inferInstance,inferInstance,t,?_⟩
  obtain ⟨i,hi⟩ := t
  have d : MonoidallyIsomorphic (mapEquivalence (V) ⋙ mapEquivalence T) (mapEquivalence R) :=
    MonoidallyIsomorphic.trans (G := mapEquivalence ((V) ⋙ T))
      ⟨mapEquivalenceComp _ _,inferInstance⟩ ⟨mapEquivalenceIso i,inferInstance⟩
  have c : MonoidallyIsomorphic ((E ⋙ A) ⋙ mapEquivalence T) J :=
    ((assoc E (O) (mapEquivalence (V))).symm.whiskerRight _).trans <|
      (assoc _ _ _).trans <| (d.whiskerLeft _).trans b.symm
  exact (c.symm.whiskerLeft _).trans <| (assoc _ _ _).symm.trans <|
    (((assoc _ _ _).symm.trans w).whiskerRight _)


/-- In a transport square with the prescribed stabilizer element, the
ordinary tensor equivalence can always be taken to be negative induction. -/
theorem recognize_square (R : Cᴹᵒᵖ ⥤ D) [R.Monoidal] [R.IsEquivalence]
    (h : MonoidallyIsomorphic ((P) ⋙ H) (P))
    (w : MonoidallyIsomorphic (((A) ⋙ E) ⋙ A) H)
    (b : MonoidallyIsomorphic J ((E ⋙ O) ⋙ mapEquivalence R)) :
    ∃ _ : Functor.IsEquivalence (K),
      MonoidallyIsomorphic ((V) ⋙ K) R ∧
      MonoidallyIsomorphic (H ⋙ mapEquivalence (K)) ((A) ⋙ J) := by
  obtain ⟨T,p,q,t,s⟩ := exchange_action J R w b
  have j := recognize_induction J T h s
  obtain ⟨i,hi⟩ := j
  let : Functor.IsEquivalence (K) := Functor.isEquivalence_of_iso i.symm
  have m : MonoidallyIsomorphic (mapEquivalence (K)) (mapEquivalence T) :=
    ⟨mapEquivalenceIso i,inferInstance⟩
  exact ⟨inferInstance,((MonoidallyIsomorphic.whiskerLeft ⟨i,hi⟩ (V))).trans t,
    (m.whiskerLeft H).trans s.symm⟩

end CatLib.FusionCenter
