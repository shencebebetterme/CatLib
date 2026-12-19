/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:17:32 +08:00
-/
module

public import CatLib.FusionCategory.Center.ExchangeSquare
public import CatLib.TensorCategory.Module.InductionSymmetry
public import CatLib.FusionCategory.Morita.CenterTranslation

/-! # One-sided bimodules and normalized center transport -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open FusionCenter DualModuleCategory MonoidallyIsomorphic
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [BraidedCategory C]
  {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C C}
attribute [local instance] linearModule
local instance oneSidedColimits (X : C) : PreservesFiniteColimits (actionLeft M.carrier X) :=
  (M.leftBy X).1
local instance oneSidedUnmop (D : Type*) [Category* D] [MonoidalCategory D] :
    (unmopFunctor D).IsEquivalence := inferInstanceAs (unmopEquiv D).functor.IsEquivalence
local notation "E" => exchange C
local notation "O" => CenterOpposite.functor C
local notation "V" => unmopFunctor C
local notation "J" => centerAction C M.carrier k
local notation "K" => (reverseBraided (A := C) ⋙ (J)) ⋙ Center.forget (DualModuleCategory C M.carrier k)

/-- The right action is identified, as a tensor functor into module
endofunctors, with negative induction from the braided left action. -/
def IsOneSided (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C C) : Prop :=
  MonoidallyIsomorphic M.rightActionDual (negativeInduction k C M.carrier)

variable (h : M.HasInverse) (s : M.IsOneSided)
include h s

theorem IsOneSided.negative_equivalence : Functor.IsEquivalence (K) := by
  let := h.rightActionDual_isEquivalence
  obtain ⟨i,_⟩ := s
  let : ((V) ⋙ K).IsEquivalence := Functor.isEquivalence_of_iso i
  exact Functor.isEquivalence_of_comp_left (V) (K)

theorem IsOneSided.transport :
    letI := s.negative_equivalence h
    MonoidallyIsomorphic ((h.centerEquivalence.equiv.functor ⋙ E) ⋙ mapEquivalence (K)) (J) := by
  let := s.negative_equivalence h
  let := h.rightActionDual_isEquivalence
  let F := h.centerEquivalence.equiv.functor
  have c : MonoidallyIsomorphic (J) ((F ⋙ O) ⋙ mapEquivalence M.rightActionDual) :=
    ⟨CentralTranslationComparison.toCenter M h.translation,
      inferInstanceAs (CentralTranslationComparison.toCenter M h.translation).hom.IsMonoidal⟩
  have b : MonoidallyIsomorphic M.rightActionDual ((V) ⋙ K) := by
    exact (show MonoidallyIsomorphic M.rightActionDual ((V) ⋙ reverseBraided (A := C) ⋙
      (J) ⋙ Center.forget _) from s).trans ((assoc _ _ _).symm.whiskerLeft _)
  obtain ⟨i,hi⟩ := b
  have d : MonoidallyIsomorphic (mapEquivalence M.rightActionDual)
      (mapEquivalence (V) ⋙ mapEquivalence (K)) := by
    apply MonoidallyIsomorphic.trans
      (G := mapEquivalence ((V) ⋙ K)) ⟨mapEquivalenceIso i,inferInstance⟩
    apply MonoidallyIsomorphic.symm
    exact ⟨mapEquivalenceComp _ _,inferInstance⟩
  exact ((assoc F (O) (mapEquivalence (V))).symm.whiskerRight _).trans <|
    (assoc _ _ _).trans <| (d.symm.whiskerLeft _).trans c.symm


/-- The symmetry constructed by induction for an invertible one-sided bimodule. -/
def IsOneSided.symmetry (h : M.HasInverse) (s : M.IsOneSided) :
    LinearBraidedEquivalence k (Center C) (Center C) :=
  (exists_stabilizer k (C := C) (M := M.carrier) (s.negative_equivalence h)).choose

theorem IsOneSided.symmetry_mem :
    BraidedAutEquivClass.of (s.symmetry h) ∈
      BraidedAutEquivClass.trivialOn k (Center.ofBraided C) :=
  (exists_stabilizer k (C := C) (M := M.carrier) (s.negative_equivalence h)).choose_spec.1

theorem IsOneSided.symmetry_transport :
    MonoidallyIsomorphic (s.symmetry h).equiv.functor
      ((E) ⋙ h.centerEquivalence.equiv.functor ⋙ E) := by
  let := s.negative_equivalence h
  have w := (exists_stabilizer k (C := C) (M := M.carrier) (s.negative_equivalence h)).choose_spec.2
  exact MonoidallyIsomorphic.cancel (mapEquivalence (K)) <| w.trans <|
    ((s.transport h).symm.whiskerLeft _).trans (assoc _ _ _).symm

end CatLib.FiniteSemisimpleBimoduleCategory
