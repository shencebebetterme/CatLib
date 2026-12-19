/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:53:16 +08:00
-/
module

public import CatLib.FusionCategory.Center.NegativeRestriction
public import CatLib.TensorCategory.BraidedRestriction

/-! # The restriction homomorphism on the stabilizer of the positive section -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Category Functor.LaxMonoidal
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
local notation "P" => Center.ofBraided C
local notation "N" => reverseBraided (A := C)
local notation "U" => Center.forget C
variable {k : Type*} [CommSemiring k] [Preadditive C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C]

theorem exists_restriction (a : trivialOn k (P)) :
    ∃ b : BraidedAutEquivClass k C, Restricts (N) a.val b := by
  obtain ⟨x,h⟩ := a
  obtain ⟨E,rfl,t⟩ := h
  obtain ⟨T,t⟩ := exists_negative E ((mem_trivialOn k (P) E).mpr t)
  exact ⟨of T,E,T,rfl,rfl,t⟩

theorem restriction_unique {a : BraidedAutEquivClass k (Center C)}
    {b c : BraidedAutEquivClass k C} (h : Restricts (N) a b) (t : Restricts (N) a c) :
    b = c := by
  let ff : (N).FullyFaithful := by
    let := reverseBraiding C
    exact centerOfBraidedFullyFaithful
  let := ff.full
  let := ff.faithful
  exact h.unique t

/-- Davydov–Nikshych (57). Restrict a symmetry trivializable on the positive
section to its centralizer, the negative section. -/
def restrictionHom (k : Type*) [CommSemiring k] (C : Type*) [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] :
    trivialOn k (Center.ofBraided C) →* BraidedAutEquivClass k C :=
  MonoidHom.mk' (fun a => (exists_restriction a).choose) fun a b =>
    restriction_unique (exists_restriction (a*b)).choose_spec
      ((exists_restriction a).choose_spec.mul (exists_restriction b).choose_spec)

theorem restricts_negative (a : trivialOn k (P)) :
    Restricts (N) a.val (restrictionHom k C a) := (exists_restriction a).choose_spec

theorem restriction_eq_iff (a : trivialOn k (P)) (b : BraidedAutEquivClass k C) :
    restrictionHom k C a = b ↔ Restricts (N) a.val b :=
  ⟨fun h => h ▸ restricts_negative a,restriction_unique (restricts_negative a)⟩

theorem restriction_eq_one_iff (a : trivialOn k (P)) :
    restrictionHom k C a = 1 ↔ a.val ∈ trivialOn k (N) := by
  rw [restriction_eq_iff,restricts_one_iff]



omit [Preadditive C] [MonoidalPreadditive C] in
theorem transparent_sections {A : Type*} [Category* A] [MonoidalCategory A]
    (J : A ⥤ C) [J.Monoidal] (h : ∀ X Y, Centralizes (J.obj X) Y) :
    MonoidallyIsomorphic (J ⋙ P) (J ⋙ N) := by
  let e (X : A) : (P).obj (J.obj X) ≅ (N).obj (J.obj X) :=
    @Center.isoMk _ _ _ _ _ ⟨𝟙 _,by
      intro Y
      rw [id_whiskerRight,whiskerLeft_id,id_comp,comp_id]
      exact ((centralizes_iff_braiding _ _).mp (h X Y)).symm⟩ (inferInstance : IsIso (𝟙 _))
  let i : J ⋙ P ≅ J ⋙ N := NatIso.ofComponents e fun f =>
    Center.ext _ _ ((comp_id (J.map f)).trans (id_comp _).symm)
  refine ⟨i,⟨Center.ext _ _ ?_,fun X Y => Center.ext _ _ ?_⟩⟩
  · change (𝟙 _ ≫ ε J) ≫ 𝟙 _ = 𝟙 _ ≫ ε J
    simp
  · change (𝟙 _ ≫ μ J X Y) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ J X Y
    simp

/-- The whole boundary image is tensor-trivializable on the Müger center. -/
theorem restriction_transparent (a : trivialOn k (P)) :
    restrictionHom k C a ∈ trivialOn k (braidedCentralizer (⊤ : ObjectProperty C)).ι := by
  let J := (braidedCentralizer (⊤ : ObjectProperty C)).ι
  have j := transparent_sections J fun X Y => X.property Y trivial
  obtain ⟨F,G,e,f,t⟩ := restricts_negative a
  have p := (mem_trivialOn k (P) F).mp (e.symm ▸ a.property)
  rw [← f,mem_trivialOn]
  let ff : (N).FullyFaithful := by
    let := reverseBraiding C
    exact centerOfBraidedFullyFaithful
  let := ff.full
  let := ff.faithful
  exact MonoidallyIsomorphic.cancel (N) <| (MonoidallyIsomorphic.assoc _ _ _).trans <| (t.symm.whiskerLeft J).trans <|
    (MonoidallyIsomorphic.assoc _ _ _).symm.trans <| (j.symm.whiskerRight _).trans <|
    (MonoidallyIsomorphic.assoc _ _ _).trans <| (p.whiskerLeft _).trans j

end CatLib.FusionCenter
