/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:19:25 +08:00
-/
module

public import CatLib.FusionCategory.Morita.OneSidedMultiplication

/-! # Recognizing one-sided bimodules from the center action -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open FusionCenter DualModuleCategory MonoidallyIsomorphic
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

section
variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory D]

private theorem forget_induced (R : A ⥤ B) [R.Monoidal] [R.IsEquivalence] :
    MonoidallyIsomorphic (mapEquivalence R ⋙ Center.forget B) (Center.forget A ⋙ R) := by
  let i : mapEquivalence R ⋙ Center.forget B ≅ Center.forget A ⋙ R :=
    NatIso.ofComponents (fun X => Iso.refl (R.obj X.1)) (fun f =>
      (Category.comp_id (R.map f.f)).trans (Category.id_comp _).symm)
  refine ⟨i,isMonoidal_of_tensor i.hom fun X Y => ?_⟩
  change (𝟙 _ ≫ 𝟙 _ ≫ μ R X.1 Y.1) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ R X.1 Y.1 ≫ R.map (𝟙 _)
  simp

private theorem inverse_right (V : A ⥤ B) [V.Monoidal] [V.IsEquivalence]
    (L : B ⥤ A) [L.Monoidal] (w : MonoidallyIsomorphic (L ⋙ V) (𝟭 B)) :
    MonoidallyIsomorphic (V ⋙ L) (𝟭 A) := by
  have u : MonoidallyIsomorphic (𝟭 A ⋙ V) V :=
    ⟨V.leftUnitor,inferInstanceAs (NatTrans.IsMonoidal V.leftUnitor.hom)⟩
  exact MonoidallyIsomorphic.cancel V <| (assoc _ _ _).trans <|
    (w.whiskerLeft _).trans ((MonoidallyIsomorphic.rightUnitor V).trans u.symm)

private theorem forget_section [BraidedCategory A] :
    MonoidallyIsomorphic (Center.ofBraided A ⋙ Center.forget A) (𝟭 A) := by
  let i : Center.ofBraided A ⋙ Center.forget A ≅ 𝟭 A :=
    NatIso.ofComponents (fun X => Iso.refl X) (fun f =>
      (Category.comp_id f).trans (Category.id_comp _).symm)
  refine ⟨i,isMonoidal_of_tensor i.hom fun X Y => ?_⟩
  change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 _
  simp

end

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [BraidedCategory C]
  {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C C}
attribute [local instance] linearModule
local instance criterionColimits (X : C) : PreservesFiniteColimits (actionLeft M.carrier X) :=
  (M.leftBy X).1
local instance criterionUnmop (D : Type*) [Category* D] [MonoidalCategory D] :
    (unmopFunctor D).IsEquivalence := inferInstanceAs (unmopEquiv D).functor.IsEquivalence
local notation "E" => exchange C
local notation "O" => CenterOpposite.functor C
local notation "V" => unmopFunctor C
local notation "J" => centerAction C M.carrier k
local notation "K" => (reverseBraided (A := C) ⋙ (J)) ⋙ Center.forget (DualModuleCategory C M.carrier k)

local notation "N" => reverseBraided (A := C)
local notation "P" => Center.ofBraided C

/-- Recover the right action from the image of the negative section.
Here the exchange accounts for the tensor order in the bimodule convention. -/
theorem oneSided_iff_exchange (h : M.HasInverse) :
    M.IsOneSided ↔ MonoidallyIsomorphic ((N) ⋙ h.centerEquivalence.equiv.functor ⋙ E) (P) := by
  constructor
  · intro s
    have b := (BraidedAutEquivClass.mem_trivialOn k (P) _).mp (s.symmetry_mem h)
    exact (exchange_positive.symm.whiskerRight _).trans <|
      (assoc _ _ _).trans <| ((s.symmetry_transport h).symm.whiskerLeft _).trans b
  intro a
  let F := h.centerEquivalence.equiv.functor
  let := h.rightActionDual_isEquivalence
  let R := M.rightActionDual
  let L := (N) ⋙ (F ⋙ O) ⋙ Center.forget Cᴹᵒᵖ
  have w : MonoidallyIsomorphic (L ⋙ V) (𝟭 C) := by
    have t : MonoidallyIsomorphic ((F ⋙ O) ⋙ mapEquivalence (V)) (F ⋙ E) := assoc _ _ _
    exact (assoc _ _ _).trans <| ((assoc _ _ _).trans <|
      ((forget_induced (V)).symm.whiskerLeft (F ⋙ O)).trans <|
      (assoc _ _ _).symm.trans (t.whiskerRight _)).whiskerLeft (N) |>.trans <|
      (assoc _ _ _).symm.trans ((a.whiskerRight _).trans forget_section)
  have c : MonoidallyIsomorphic (J) ((F ⋙ O) ⋙ mapEquivalence R) :=
    ⟨CentralTranslationComparison.toCenter M h.translation,
      inferInstanceAs (CentralTranslationComparison.toCenter M h.translation).hom.IsMonoidal⟩
  have z : MonoidallyIsomorphic (L ⋙ R) ((N) ⋙ (J) ⋙ Center.forget _) :=
    (assoc _ _ _).trans <| ((assoc _ _ _).trans <|
      ((forget_induced R).symm.whiskerLeft (F ⋙ O)).trans <|
      (assoc _ _ _).symm.trans (c.symm.whiskerRight _)).whiskerLeft (N)
  have u : MonoidallyIsomorphic (𝟭 _ ⋙ R) R :=
    ⟨R.leftUnitor,inferInstanceAs (NatTrans.IsMonoidal R.leftUnitor.hom)⟩
  exact u.symm.trans <| ((inverse_right (V) L w).symm.whiskerRight _).trans <|
    (assoc _ _ _).trans (z.whiskerLeft _)


/-- Theorem 4.3 on invertible bimodule representatives. In the left-to-right
transport convention the distinguished section is the negative one. -/
theorem oneSided_iff_negative (t : BraidingTwist C) (h : M.HasInverse) :
    M.IsOneSided ↔ BraidedAutEquivClass.of h.centerEquivalence ∈
      BraidedAutEquivClass.trivialOn k (N) := by
  rw [oneSided_iff_exchange h,BraidedAutEquivClass.mem_trivialOn]
  exact ⟨fun a => MonoidallyIsomorphic.cancel (E)
    ((assoc _ _ _).trans (a.trans (exchange_negative t).symm)),
    fun b => (assoc _ _ _).symm.trans ((b.whiskerRight _).trans (exchange_negative t))⟩

variable {B D : FiniteSemisimpleBimoduleCategory.{u+1,u} k C C}

/-- One-sidedness is preserved by any relative product of invertible interfaces. -/
theorem IsOneSided.product (t : BraidingTwist C)
    (a : M.HasInverse) (b : B.HasInverse) (c : D.HasInverse)
    (s : M.IsOneSided) (r : B.IsOneSided)
    (T : BimoduleTensorProduct.{u,u+1} k C C C M.carrier B.carrier D.carrier) :
    D.IsOneSided := by
  rw [oneSided_iff_negative t c,
    BraidedAutEquivClass.of_eq_iff.mpr (T.centerEquivalence_isomorphic a b c),
    ← BraidedAutEquivClass.of_mul]
  exact Subgroup.mul_mem _ ((oneSided_iff_negative t b).mp r) ((oneSided_iff_negative t a).mp s)

/-- Both the image criterion and the multiplication of the symmetries
are statements about the actual relative tensor product. -/
theorem IsOneSided.product_symmetry (t : BraidingTwist C)
    (a : M.HasInverse) (b : B.HasInverse) (c : D.HasInverse)
    (s : M.IsOneSided) (r : B.IsOneSided)
    (T : BimoduleTensorProduct.{u,u+1} k C C C M.carrier B.carrier D.carrier) :
    ∃ p : D.IsOneSided, p.stabilizer c = r.stabilizer b * s.stabilizer a :=
  ⟨s.product t a b c r T,stabilizer_product t a b c s r _ T⟩

end CatLib.FiniteSemisimpleBimoduleCategory
