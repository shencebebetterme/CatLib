/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:58:28 +08:00
-/
module

public import CatLib.Classification.RankFive.PrimeUnits
public import CatLib.TensorCategory.Equivariantization.Dominance
public import CatLib.TensorCategory.Equivariantization.SimpleCarrier
public import CatLib.TensorCategory.Equivariantization.Rigid
import CatLib.FusionCategory.Grading.TambaraYamagamiImage

/-! # No elementary abelian two-group quotient with five lines

In rank five with four invertible simples, the one remaining simple must cover
all nontrivial lines in a quotient with five lines. In an equivariantization,
any two such constituents are translates. In particular some group element
sends a generator to its square. That element cannot be an involution.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {D : Type*} [Category* D] [FusionCategory ℂ D]

private theorem fifth_line (card : Nat.card (Skeleton D)ˣ = 5) (x : (Skeleton D)ˣ) :
    x ^ 5 = 1 := by
  let : Finite (Skeleton D)ˣ := Nat.finite_of_card_ne_zero (by omega)
  exact card ▸ pow_card_eq_one'

omit [Fintype (SimpleClass C)] in
private theorem quotient_vacuum (unitOrder : Nat.card (Skeleton C)ˣ = 4)
    (card : Nat.card (Skeleton D)ˣ = 5) (F : C ⥤ D) [F.Monoidal]
    (X : C) (hx : IsTensorInvertible X) : toSkeleton (F.obj X) = 1 := by
  let a := ((isTensorInvertible_iff_isUnit X).mp hx).unit
  let b := Units.map (Skeleton.monoidHom F) a
  let : Finite (Skeleton C)ˣ := Nat.finite_of_card_ne_zero (by omega)
  have e4 : a ^ 4 = 1 := unitOrder ▸ pow_card_eq_one'
  have b4 : b ^ 4 = 1 := by unfold b; rw [← map_pow, e4, map_one]
  have b5 := fifth_line card b
  rw [show 5 = 4 + 1 by decide,pow_succ,b4,one_mul] at b5
  refine Eq.trans ?_ (congrArg Units.val b5)
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨F.mapIso (fromSkeletonToSkeletonIso X).symm⟩

omit [Fintype (SimpleClass C)] in
private theorem covers_lines (unitOrder : Nat.card (Skeleton C)ˣ = 4)
    (card : Nat.card (Skeleton D)ˣ = 5)
    (F : C ⥤ D) [F.Monoidal] [F.Additive] (dom : IsDominant F)
    (i : SimpleClass C) (unique : ∀ j : SimpleClass C, j ≠ i → IsTensorInvertible j.rep)
    (X : D) [Simple X] (ne : toSkeleton X ≠ 1) :
    ∃ f : X ⟶ F.obj i.rep, f ≠ 0 := by
  obtain ⟨j,h⟩ := TensorConstituents.surjective_of_dominant ℂ F dom (SimpleClass.of X)
  by_cases eq : j = i
  · subst j
    obtain ⟨f,hf⟩ := h
    refine ⟨(SimpleClass.repOfIso X).inv ≫ f,fun z => hf ?_⟩
    simpa using congrArg ((SimpleClass.repOfIso X).hom ≫ ·) z
  obtain ⟨a⟩ := TensorConstituents.iso_of_invertible ℂ F h (unique j eq)
  exact (ne ((toSkeleton_eq_toSkeleton_iff.mpr
    ⟨(SimpleClass.repOfIso X).symm ≪≫ a⟩).trans (quotient_vacuum unitOrder card F _ (unique j eq)))).elim

/-- In an equivariantization with the given ranks the action on nontrivial
lines cannot have exponent two. In particular the acting group is not Klein. -/
theorem no_klein_quotient (rank : Fintype.card (SimpleClass C) = 5)
    (unitOrder : Nat.card (Skeleton C)ˣ = 4) {H : Type*} [Group H] [Fintype H]
    (invol : ∀ h : H, h * h = 1) [CategoricalGroupAction H D] [TensorGroupAction ℂ H D]
    (card : Nat.card (Skeleton D)ˣ = 5) (E : C ≌ EquivariantObject H D)
    [E.functor.Monoidal] : False := by
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit ℂ
  let : Finite (Skeleton D)ˣ := Nat.finite_of_card_ne_zero (by omega)
  let : Nontrivial (Skeleton D)ˣ := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,ne⟩ := exists_ne (1 : (Skeleton D)ˣ)
  have ne2 : a ^ 2 ≠ 1 := by
    intro sq
    have e := fifth_line card a
    rw [show 5 = 2 * 2 + 1 by decide,pow_succ,pow_mul,sq,one_pow,one_mul] at e
    exact ne e
  let X := (fromSkeleton D).obj a.val
  have cls : toSkeleton X = a.val := toSkeleton_fromSkeleton_obj _
  have ix : IsTensorInvertible X := (isTensorInvertible_iff_isUnit X).mpr (cls ▸ a.isUnit)
  let : Simple X := ix.simple
  let : Simple (X ⊗ X) := (ix.tensor ix).simple
  obtain ⟨i,u⟩ := near_of_four rank (ClosedSimpleClasses.invertibles ℂ C)
    (pointed_order.trans unitOrder)
  let F := E.functor ⋙ EquivariantObject.forget H D
  have all := covers_lines unitOrder card F (EquivariantObject.dominant_forget E)
    i (fun j hj => (u j).mpr hj)
  obtain ⟨f,hf⟩ := all X (by rw [cls]; exact fun h => ne (Units.ext h))
  obtain ⟨g,hg⟩ := all (X ⊗ X) (by
    rw [Skeleton.toSkeleton_tensorObj,cls]
    exact fun h => ne2 (Units.ext (by rw [sq]; exact h)))
  let Y := E.functor.obj i.rep
  let : Simple Y := simple_obj E.functor _
  obtain ⟨w,⟨e⟩⟩ := EquivariantObject.exists_iso_act_of_nonzero ℂ (Y := Y) hf hg
  let t := (mulIso D w w ≪≫ eqToIso (by rw [invol w]) ≪≫ oneIso H D).app X
  let s := (e ⊗ᵢ e) ≪≫ Functor.Monoidal.μIso (act D w) X X ≪≫ (act D w).mapIso e ≪≫ t
  have c := toSkeleton_eq_toSkeleton_iff.mpr ⟨s⟩
  change toSkeleton ((X ⊗ X) ⊗ (X ⊗ X)) = toSkeleton X at c
  simp only [Skeleton.toSkeleton_tensorObj,cls] at c
  have eq : a ^ 4 = a := by
    rw [show 4 = 2 * 2 by decide,pow_mul,sq,sq]
    exact Units.ext c
  have a5 := fifth_line card a
  rw [show 5 = 4 + 1 by decide,pow_succ,eq,← sq] at a5
  exact ne2 a5

end CatLib.RankFive
