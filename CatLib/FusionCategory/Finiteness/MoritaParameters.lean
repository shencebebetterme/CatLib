/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:01:35 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.MoritaPreimage
public import CatLib.TensorCategory.Module.PostcomposeEquivalence
public import CatLib.FusionCategory.Pointed.SizedWitness
public import CatLib.FusionCategory.Center.MoritaCriterion

/-! # Module categories under categorical Morita equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.SemisimpleModuleModel
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction DualModuleCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{u} C] [FusionCategory k C]
    {B : Type u} [Category.{u} B] [FusionCategory k B]
    {M : Type u} [Category.{u} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ

section Witness
variable (e : MoritaDualEquivalence (C := C) («D» := B) k M)
    (em : IsExactModuleAction C M)

/-- The module R is the category of module functors from M into N,
with the reverse dual acting by precomposition. -/
def Realizes (R : SemisimpleModuleModel.{u+1} k B) (N : SemisimpleModuleModel.{u+1} k C) : Prop :=
  letI := e.reverseEquivalence.inverseMonoidal
  letI := RestrictAction.action e.reverseEquivalence.inverse R.carrier
  Nonempty (ModuleEquivalence D R.carrier (RightExactModuleFunctor C M N.carrier k))

include em in
theorem exists_realization (R : SemisimpleModuleModel.{u+1} k B) :
    ∃ N, Realizes e R N := by
  have er : IsExactModuleAction B R.carrier := fun _ _ _ => projective_of_semisimple R.semisimple _
  let t := R.comparison
  let := t.finiteAbelian_of_finiteTensor er
  let d := reverseFiniteMultitensorOfExact k em
  let : RigidCategory D := d.rigid
  let := e.reverseEquivalence.inverseMonoidal
  let r := e.reverseEquivalence.inverse
  let : r.Additive := Functor.additive_of_preserves_binary_products _
  let := RestrictAction.action r R.carrier
  let lin := RestrictAction.linear (M := R.carrier) r k
  let : Projective (𝟙_ C) := FusionCategory.projective k _
  have ss := em.semisimple k
  obtain ⟨N,F,_⟩ := moritaPreimage ss (e.nonempty_simples ss) lin
    (RestrictAction.exact r er) (t.restrictAlong r)
  exact ⟨N,F⟩

omit [IsAlgClosed k] [CharZero k] [FiniteAbelianCategory k M] [LinearModuleCategory C M k] in
theorem equivalent_of_realizes {R S : SemisimpleModuleModel.{u+1} k B}
    {N P : SemisimpleModuleModel.{u+1} k C} (a : Realizes e R N) (b : Realizes e S P)
    (E : ModuleEquivalence C N.carrier P.carrier) :
    Nonempty (ModuleEquivalence B R.carrier S.carrier) := by
  let := e.reverseEquivalence.inverseMonoidal
  let r := e.reverseEquivalence.inverse
  let := RestrictAction.action r R.carrier
  let := RestrictAction.action r S.carrier
  let : E.toFunctor.Linear k := ModuleFunctor.linearOfAction k E.toModuleFunctor
  let F : RightExactModuleFunctor C N.carrier P.carrier k :=
    ⟨E.toModuleFunctor,ModuleFunctor.equiv_rightExactLinear k E⟩
  let : F.obj.toFunctor.IsEquivalence := E.isEquivalence
  let H : ModuleEquivalence D (RightExactModuleFunctor C M N.carrier k)
      (RightExactModuleFunctor C M P.carrier k) :=
    { toModuleFunctor := equivariantPostcompose M F
      isEquivalence := RightExactModuleFunctor.postcompose_isEquivalence M F }
  obtain ⟨A⟩ := a
  obtain ⟨V⟩ := b
  let W := (A.trans H).trans V.inverse
  exact ⟨{ toModuleFunctor := RestrictAction.extend (M := R.carrier) (N := S.carrier) r W.toModuleFunctor
           isEquivalence := W.isEquivalence }⟩

end Witness

variable (k) in
/-- Equivalence classes of nonzero indecomposable semisimple module categories. -/
abbrev Classes (V : Type*) [Category* V] [FusionCategory k V] :=
  Quotient (moduleSetoid.{u+1} k V)

section Witness
variable (e : MoritaDualEquivalence (C := C) («D» := B) k M)
    (em : IsExactModuleAction C M)

include em in
theorem exists_injection :
    ∃ f : Classes k B → Classes k C, Function.Injective f ∧
      ∀ x, ∃ N, f x = Quotient.mk _ N ∧ Realizes e x.out N := by
  choose N h using fun x : Classes k B => exists_realization e em x.out
  refine ⟨fun x => Quotient.mk _ (N x),?_,fun x => ⟨N x,rfl,h x⟩⟩
  intro x y eq
  obtain ⟨E⟩ := Quotient.exact (s := moduleSetoid.{u+1} k C) eq
  have t := equivalent_of_realizes e (h x) (h y) E
  exact x.out_eq.symm.trans ((Quotient.sound (s := moduleSetoid.{u+1} k B) t).trans y.out_eq)

end Witness

theorem card_le_of_morita (h : AreCategoricallyMoritaEquivalent.{u,u} k C B) :
    Nat.card (Classes k B) ≤ Nat.card (Classes k C) := by
  obtain ⟨M,cat,ab,lin,act,lc,fin,em,_,⟨e⟩⟩ := h.exists_finite_faithful
  obtain ⟨f,hf,_⟩ := exists_injection e em
  let := finite_classes.{u+1} k C
  exact Nat.card_le_card_of_injective f hf

/-- Ostrik, Proposition 2.1. The inverse map sends N to Fun_C(M,N),
as witnessed by the realization for each class. -/
theorem witness_bijection (e : MoritaDualEquivalence (C := C) («D» := B) k M)
    (em : IsExactModuleAction C M) :
    ∃ f : Classes k B ≃ Classes k C,
      ∀ x, ∃ N, f x = Quotient.mk _ N ∧ Realizes e x.out N := by
  have h : AreCategoricallyMoritaEquivalent.{u,u} k C B :=
    ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, em, ⟨e⟩⟩
  obtain ⟨f,hf,t⟩ := exists_injection e em
  let := finite_classes.{u+1} k C
  let := finite_classes.{u+1} k B
  let := Fintype.ofFinite (Classes k C)
  let := Fintype.ofFinite (Classes k B)
  have eq := le_antisymm (card_le_of_morita h) (card_le_of_morita h.symm)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at eq
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,eq⟩),t⟩

theorem exists_bijection (h : AreCategoricallyMoritaEquivalent.{u,u} k C B) :
    Nonempty (Classes k B ≃ Classes k C) := by
  obtain ⟨M,cat,ab,lin,act,lc,fin,em,_,⟨e⟩⟩ := h.exists_finite_faithful
  exact ⟨(witness_bijection e em).choose⟩

section Change
variable {V W : Type*} [Category.{u} V] [Category.{u} W] [FusionCategory k V] [FusionCategory k W]

variable (k) in
/-- Restricting the action along a tensor equivalence gives a bijection. -/
def restrictEquiv (E : V ≌ W) [E.functor.Monoidal] [E.functor.Linear k] :
    Classes k W ≃ Classes k V := by
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let := E.inverseMonoidal
  let := finite_classes.{u+1} k V
  let := finite_classes.{u+1} k W
  let := Fintype.ofFinite (Classes k V)
  let := Fintype.ofFinite (Classes k W)
  have f := restrictClasses_injective.{_,u+1} k E.functor
  have g := restrictClasses_injective.{_,u+1} k E.inverse
  have eq := le_antisymm (Fintype.card_le_of_injective _ f) (Fintype.card_le_of_injective _ g)
  exact Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨f,eq⟩)

/-- Transport through the centers. Small equivalent models keep the morphisms
of the module functor categories in the universe of k. -/
def ofCenterEquivalence (Z : LinearBraidedEquivalence k (Center V) (Center W)) :
    Classes k V ≃ Classes k W := by
  apply Classical.choice
  obtain ⟨A,E,linE,⟨monE⟩⟩ := FusionCategory.exists_equivalentModel.{u,u,u} k V
  obtain ⟨B',F,linF,⟨monF⟩⟩ := FusionCategory.exists_equivalentModel.{u,u,u} k W
  let Y := ((FusionCenter.braidedEquivalence (k := k) E).trans Z).trans
    (FusionCenter.braidedEquivalence (k := k) F).symm
  exact ⟨((restrictEquiv k E).trans (exists_bijection Y.moritaOfCenters).some).trans
    (restrictEquiv k F).symm⟩

end Change
end CatLib.SemisimpleModuleModel
