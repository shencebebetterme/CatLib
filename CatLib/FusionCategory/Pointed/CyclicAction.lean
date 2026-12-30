/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:58:16 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.GradedAutomorphism
public import CatLib.GroupTheory.CyclicFixed
public import CatLib.TensorCategory.Equivariantization
public import CatLib.FusionCategory.Braid.GeneratorComparison
public import CatLib.Models.GradedVec.Twist.BraidedClassification
import CatLib.CategoryTheory.Monoidal.Bimonad.BraidedComparison
import CatLib.TensorCategory.SimpleFamily
import CatLib.TensorCategory.SimpleGroup.Properties
import CatLib.TensorCategory.SimpleGroup.Laws

/-! # Tensor actions on a prime number of lines

If the square of one action functor moves a line, the associator class
is trivial. Transport the ordinary commutativity constraint to the given
pointed category. Its diagonal is the identity on every simple object.
The cyclic generator test makes it symmetric and proves that every
tensor autoequivalence preserves it, with the original tensorator.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorCategory CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

section
variable {D : Type*} [Category* D] [MonoidalCategory D] [Limits.HasZeroMorphisms D]
    {G : Type*} [Group G] {x : G → D}

/-- The tensor powers of a generator exhaust all simple classes. -/
theorem TensorCategory.IsGroupOfSimples.cover_of_generator (hx : IsGroupOfSimples x)
    {g : G} (gen : ∀ a, a ∈ Subgroup.zpowers g) (i : SimpleClass D) :
    ∃ n, Nonempty (Retract i.rep (ActionLink.level (x g) n)) := by
  let := hx.finite
  have powers (n : ℕ) : Nonempty (x (g^n) ≅ ActionLink.level (x g) n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact hx.unit_iso hx.simple_unit
    | succ n ih =>
      rw [pow_succ']
      exact ⟨(hx.tensor_iso _ _).some.symm ≪≫ whiskerLeftIso _ ih.some⟩
  obtain ⟨a,⟨j⟩⟩ := hx.exists_iso i.rep inferInstance
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (gen a))
  exact ⟨n,⟨Retract.ofIso (j ≪≫ (powers n).some)⟩⟩

end

section
variable {k : Type*} [Field k] {D : Type*} [Category* D] [FusionCategory k D]
    [b : BraidedCategory D] {X : D}

/-- It suffices to check symmetry on the crossing of a tensor generator. -/
theorem symmetry_of_levels
    (cover : ∀ i : SimpleClass D, ∃ n, Nonempty (Retract i.rep (ActionLink.level X n)))
    (cross : (β_ X X).hom = (β_ X X).inv) (Y Z : D) :
    (β_ Y Z).hom ≫ (β_ Z Y).hom = 𝟙 _ := by
  have h := braiding_ext_of_levels (k := k) cover b (reverseBraiding D) cross
  have e : (β_ Y Z).hom = (β_ Z Y).inv :=
    congrArg (fun t => (@BraidedCategory.braiding D _ _ t Y Z).hom) h
  rw [e,Iso.inv_hom_id]

end

namespace TensorCategory.IsGroupOfSimples
open AbelianThreeCocycle
universe u
variable {G : Type u} [CommGroup G]

/-- A moved square gives a marked presentation by ordinary graded vector spaces. -/
theorem untwisted_of_moved_square (k : Type u) [Field k] [IsAlgClosed k]
    {D : Type*} [Category* D] [FusionCategory k D] {x : G → D}
    (hx : IsGroupOfSimples x) (prime : (Nat.card G).Prime)
    (A : D ⥤ D) [A.Monoidal] [A.Linear k] [A.IsEquivalence]
    {X : D} [Simple X] (moves : ¬ Nonempty (A.obj (A.obj X) ≅ X)) :
    ∃ (E : Vec (1 : cocycles G kˣ) ≌ D) (_ : E.functor.Monoidal) (_ : E.functor.Additive)
      (_ : E.functor.Linear k), ∀ a, Nonempty (E.functor.obj (GradedVec.line k a) ≅ x a) := by
  let := hx.finite
  let := Fintype.ofFinite G
  obtain ⟨e,move⟩ := (hx.map_of_isEquivalence A).exists_mulEquiv hx
  have sq : ∃ a : G, e (e a) ≠ a := by
    obtain ⟨a,⟨s⟩⟩ := hx.exists_iso X inferInstance
    exact ⟨a,fun eq => moves ⟨A.mapIso (A.mapIso s ≪≫ (move a).some) ≪≫
      (move (e a)).some ≪≫ eqToIso (congrArg x eq) ≪≫ s.symm⟩⟩
  obtain ⟨ω,h,n,F,m,add,lin,eq,marks⟩ := hx.normalizedGradedEquivalence k
  have fixed := (h.cohomologyClass_eq_iff _).mp
    (TwistedGradedVec.class_fixed h F marks A e move)
  have t := h.trivial_of_moved_square n prime e fixed sq
  let v := (1 : cocycles G kˣ)
  obtain ⟨R,rl,⟨rm⟩,r⟩ := (TwistedGradedVec.equivalent_preserving_lines_iff
    (Laws.pentagon v.property) h).mpr ((h.cohomologyClass_eq_iff _).mpr t).symm
  let := Functor.additive_of_preserves_binary_products R.functor
  let J := R.functor ⋙ F
  exact ⟨J.asEquivalence,(inferInstance : J.Monoidal),(inferInstance : J.Additive),
    (inferInstance : J.Linear k),fun a => ⟨F.mapIso (r a).some ≪≫ (marks a).some⟩⟩

end TensorCategory.IsGroupOfSimples

namespace CategoricalGroupAction
open AbelianThreeCocycle
variable (H D : Type*) [Group H] [Category* D] [FusionCategory ℂ D]
    [CategoricalGroupAction H D] [TensorGroupAction ℂ H D]

/-- The equivariantization of a pointed category of prime rank is symmetric
whenever the action on lines contains a permutation of order greater than two.
No braiding on the original category or action is part of the hypotheses. -/
theorem cyclic_symmetric (prime : (Nat.card (Skeleton D)ˣ).Prime)
    (pt : IsPointedTensorCategory (C := D))
    (moves : ∃ (g : H) (X : D), IsTensorInvertible X ∧
      ¬ Nonempty ((act D g).obj ((act D g).obj X) ≅ X)) :
    Nonempty (SymmetricCategory (EquivariantObject H D)) := by
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit ℂ
  let := SimpleClass.fintype ℂ D
  let := Fact.mk prime
  let G := Multiplicative (ZMod (Nat.card (Skeleton D)ˣ))
  let e : G ≃* (Skeleton D)ˣ := zmodCyclicMulEquiv (isCyclic_of_prime_card rfl)
  let x := fun a => ((simpleClassEquivTensorUnits pt).symm (e a)).rep
  have hx : IsGroupOfSimples x := pt.isGroupOfSimples.comp_mulEquiv e
  obtain ⟨g,X,inv,move⟩ := moves
  let := inv.simple
  obtain ⟨E,m,a,l,marks⟩ := hx.untwisted_of_moved_square ℂ
    (by rw [Nat.card_congr e.toEquiv]; exact prime) (act D g) move
  let v := (1 : cocycles G ℂˣ)
  let := GradedVec.twistedBraiding v.property
  let b := Bimonad.transported E
  let := Bimonad.forward_braided E
  have diag (Y : D) [Simple Y] : (β_ Y Y).hom = 𝟙 _ := by
    obtain ⟨y,⟨i⟩⟩ := hx.exists_iso Y inferInstance
    have t := braiding_self_eq_smul_of_iso ((marks y).some ≪≫ i.symm)
      (image_self_line v E.functor y)
    change (β_ Y Y).hom = (1 : ℂ) • 𝟙 _ at t
    exact t.trans (one_smul _ _)
  let : IsCyclic G := isCyclic_of_prime_card (Nat.card_congr e.toEquiv)
  obtain ⟨u,gen⟩ := IsCyclic.exists_generator (α := G)
  let := hx.simple u
  have cover := hx.cover_of_generator gen
  have cross : (β_ (x u) (x u)).hom = (β_ (x u) (x u)).inv := by
    have w := (β_ (x u) (x u)).hom_inv_id
    rw [diag,Category.id_comp] at w
    rw [diag,w]
  let s : SymmetricCategory D := { b with symmetry := symmetry_of_levels (k := ℂ) cover cross }
  let br : IsBraidedGroupAction H D := by
    refine ⟨fun h => ?_⟩
    let F := act D h
    let : F.Additive := Functor.additive_of_preserves_binary_products _
    let : Simple (F.obj (x u)) := simple_obj F _
    apply PreservesCrossing.of_levels (k := ℂ) F cover
    unfold PreservesCrossing
    rw [diag,diag,F.map_id,Category.comp_id,Category.id_comp]
  exact ⟨SymmetricCategory.ofFaithful (EquivariantObject.forget H D)⟩

end CategoricalGroupAction
end CatLib
