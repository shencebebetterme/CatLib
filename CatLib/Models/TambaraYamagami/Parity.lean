/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:06:29 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Presentation
public import CatLib.FusionCategory.GradedComponents
public import CatLib.TensorCategory.SimpleGroup.Laws

/-! # The canonical parity grading from the Tambara–Yamagami fusion rules -/

@[expose] public section

universe z
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {A : Type z} [AddCommGroup A] [DecidableEq A]
    (k : Type z) [Field k] [IsAlgClosed k] {C : Type*} [Category.{z} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (e : Label A ≃ SimpleClass C)
    (hmul : ∀ a b c : Label A, fusionMultiplicity k (e a).rep (e b).rep (e c).rep = fusion a b c)

def parity : Label A → Multiplicative (ZMod 2)
  | .grp _ => 1
  | .duality => Multiplicative.ofAdd 1

def parityGrading : FusionGrading k C (Multiplicative (ZMod 2)) where
  degree i := parity (e.symm i)
  mul_degree i j l nz := by
    change (fusionClassBasis k).repr (fusionClassBasis k i * fusionClassBasis k j) l ≠ 0 at nz
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    obtain ⟨c,rfl⟩ := e.surjective l
    rw [fusionClassBasis_mul_coeff,hmul] at nz
    cases a <;> cases b <;> cases c <;> simp [fusion,parity] at nz ⊢
    decide

local notation "γ" => parityGrading k e hmul

theorem parity_degree (a : Label A) : (γ).degree (e a) = parity a := by
  simp [parityGrading]

theorem parity_faithful : (γ).IsFaithful := by
  intro g
  have h : g = 1 ∨ g = Multiplicative.ofAdd 1 := by revert g; decide
  rcases h with rfl|rfl
  · exact ⟨e (.grp 0), parity_degree k e hmul _⟩
  · exact ⟨e .duality, parity_degree k e hmul _⟩

def evenLabels : Multiplicative A ≃ SimpleClass ((γ).Component 1) := by
  refine Equiv.trans ?_ ((γ).componentSimpleEquiv 1).symm
  apply Equiv.ofBijective (fun a : Multiplicative A =>
    (⟨e (.grp a.toAdd),parity_degree k e hmul _⟩ : {i // (γ).degree i = 1}))
  constructor
  · intro a b h
    exact Multiplicative.toAdd.injective (Label.grp.inj (e.injective (congrArg Subtype.val h)))
  · rintro ⟨i,hi⟩
    obtain ⟨a,rfl⟩ := e.surjective i
    rw [parity_degree] at hi
    cases a with
    | grp x => exact ⟨Multiplicative.ofAdd x,rfl⟩
    | duality => exact absurd hi (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide)

def evenRep (a : Multiplicative A) :
    (evenLabels k e hmul a).rep.obj ≅ (e (.grp a.toAdd)).rep := by
  let i := evenLabels k e hmul a
  have he : ((γ).componentSimpleEquiv 1 i).val = e (.grp a.toAdd) := by
    exact congrArg Subtype.val (((γ).componentSimpleEquiv 1).apply_symm_apply
      ⟨e (.grp a.toAdd), parity_degree k e hmul _⟩)
  let := (γ).simple_underlying i.rep
  exact (SimpleClass.repOfIso i.rep.obj).symm ≪≫ eqToIso (congrArg SimpleClass.rep he)

omit [Fintype (SimpleClass C)] in
include hmul in
theorem group_tensor (a : A) (b : Label A) :
    Nonempty ((e (.grp a)).rep ⊗ (e b).rep ≅ (e (match b with
      | .grp c => .grp (a+c) | .duality => .duality)).rep) := by
  let E := SimpleClass.gradedEquivalence e (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple k)
  refine ⟨E.functor.preimageIso (GradedVec.isoOfFiberFinrankEq _ _ ?_)⟩
  intro c
  change fusionMultiplicity k (e (.grp a)).rep (e b).rep (e c).rep =
    Module.finrank k ((e c).rep ⟶ (e _).rep)
  rw [hmul,simpleClass_hom_finrank]
  cases b <;> cases c <;> simp [fusion,eq_comm]


/-- The given even labels form the whole group of simple objects of the
neutral component. The choice of representatives can be arbitrary. -/
theorem even_isGroupOfSimples [Finite A] (x : Multiplicative A → (γ).Component 1)
    (r : ∀ a, (x a).obj ≅ (e (.grp a.toAdd)).rep) : TensorCategory.IsGroupOfSimples x := by
  let := (γ).neutralFusionCategory
  let P := (γ).component k C 1
  let f := evenLabels k e hmul
  let j (a) : x a ≅ (f a).rep := P.isoMk (r a ≪≫ (evenRep k e hmul a).symm)
  refine TensorCategory.IsGroupOfSimples.of_simple_unit (FusionCategory.simpleUnit k)
    (fun a => Simple.of_iso (j a)) (fun X hX => ?_) (fun a b => ?_)
  · obtain ⟨a,ha⟩ := f.surjective (SimpleClass.of X)
    refine ⟨a, ⟨(SimpleClass.repOfIso X).symm ≪≫
      eqToIso (congrArg SimpleClass.rep ha.symm) ≪≫ (j a).symm⟩, fun b h => ?_⟩
    apply f.injective
    rw [ha]
    exact (SimpleClass.eq_of_iso ((j b).symm ≪≫ h.some.symm ≪≫ (SimpleClass.repOfIso X).symm))
  · obtain ⟨i⟩ := group_tensor k e hmul a.toAdd (.grp b.toAdd)
    exact ⟨P.isoMk ((r a ⊗ᵢ r b) ≪≫ i ≪≫ (r (a * b)).symm)⟩

/-- The odd sector has exactly one isomorphism class of simple objects. -/
theorem odd_unique {X : C} [Simple X] (hx : (γ).component k C (Multiplicative.ofAdd 1) X) :
    Nonempty (X ≅ (e .duality).rep) := by
  have d : (γ).degree (SimpleClass.of X) = Multiplicative.ofAdd 1 :=
    ((γ).component_simple_rep _ _).mp
      (((γ).component k C _).prop_of_iso (SimpleClass.repOfIso X).symm hx)
  obtain ⟨a,ha⟩ := e.surjective (SimpleClass.of X)
  rw [← ha, parity_degree] at d
  cases a with
  | grp _ => exact absurd d (show (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 by decide)
  | duality => exact ⟨(SimpleClass.repOfIso X).symm ≪≫ eqToIso (congrArg SimpleClass.rep ha.symm)⟩

end CatLib.TambaraYamagami
