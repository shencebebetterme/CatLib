/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:40:05 +08:00
-/
module

public import CatLib.FusionCategory.Grading.MinimalNonpointed
public import CatLib.FusionCategory.Grading.LargestEven

/-! # The pointed radical and minimal Tannakian subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

open FusionCenter
attribute [local instance] fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

set_option quotPrecheck false
local notation "P" => invertibles k C
local notation "R" => (invertibles k C).centralizer
local notation "E" => invertibles k C ⊓ (invertibles k C).centralizer

@[instance_reducible] def finiteSub : Finite (Sub) := Finite.of_injective (fun S : Sub => S.mem) (by
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h
  cases h
  rfl)

omit [Fintype (SimpleClass C)] in
theorem bottom_eq_trivial : (⊥ : Sub) = trivial k :=
  le_antisymm bot_le (trivial_le _)

theorem adjoint_le_pointed_centralizer : (⊤ : Sub).adjoint ≤ R := by
  apply (le_centralizer_iff ..).mpr
  apply (property_le_iff ..).mp
  rw [centralizer,centralizerClasses_property,property_adjoint,
    braidedCentralizer_adjoint_eq_projective]
  intro X hx Y _ U V _ _ a _ _ _
  have mem := (P).property.prop_of_mono a hx
  have hu : IsTensorInvertible U :=
    (show IsTensorInvertible (SimpleClass.of U).rep from mem _
      ⟨(SimpleClass.repOfIso U).hom,(isIso_iff_nonzero _).mp inferInstance⟩).of_iso
        (SimpleClass.repOfIso U)
  let := hu.isEquivalence_tensorLeft
  let : Simple (U ⊗ V) := simple_obj (tensorLeft U) V
  exact exists_unit_smul_id (split_of_isAlgClosed C k _) (doubleBraiding U V)

omit [Fintype (SimpleClass C)] in
theorem pointed_radical_symmetric : (E) ≤ (E).centralizer :=
  (inf_le_right : (E) ≤ R).trans (centralizer_antitone inf_le_left)

variable [CharZero k]

/-- With no nonzero even part in the pointed radical its dimension
is at most two. -/
theorem radical_bound
    (no : ∀ T : Sub, T ≤ (E) → T.Tannakian → T = ⊥) :
    (E).fpDim ≤ 2 := by
  obtain ⟨T,h,t,b,_⟩ := largest_even _ (pointed_radical_symmetric (k := k) (C := C))
  rwa [no T h t,bottom_eq_trivial,fpDim_trivial,mul_one] at b

def MinimalEven (S T : Sub) : Prop := Minimal (fun U : Sub => U ≤ S ∧ U.Tannakian ∧ U ≠ ⊥) T

omit [CharZero k] [Fintype (SimpleClass C)] in
theorem MinimalEven.disjoint {S T A : Sub} (s : A.MinimalEven S) (t : A.MinimalEven T)
    (ne : S ≠ T) : S ⊓ T = ⊥ := by
  by_contra h
  have p : S ⊓ T ≤ A ∧ (S ⊓ T).Tannakian ∧ S ⊓ T ≠ ⊥ :=
    ⟨inf_le_left.trans s.1.1,s.1.2.1.of_le inf_le_left,h⟩
  exact ne (le_antisymm ((s.2 p inf_le_left).trans inf_le_right)
    ((t.2 p inf_le_right).trans inf_le_left))

omit [CharZero k] in
theorem minimal_even_adjoint (int : IsIntegralFusion (C := C) k)
    (no : ∀ T : Sub, T ≤ (E) → T.Tannakian → T = ⊥)
    {T : Sub} (t : (R).MinimalEven T) : T.adjoint = T := by
  have np : ¬ T ≤ P := fun h => t.1.2.2 (no _ (le_inf h t.1.1) t.1.2.1)
  refine le_antisymm T.adjoint_le_self (t.2 ⟨T.adjoint_le_self.trans t.1.1,
    t.1.2.1.of_le T.adjoint_le_self,?_⟩ T.adjoint_le_self)
  intro eq
  have b := T.four_le_adjoint int np
  rw [eq,bottom_eq_trivial,fpDim_trivial] at b
  norm_num at b

end CatLib.ClosedSimpleClasses
