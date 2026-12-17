/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:49:35 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.SkewEvaluation

/-! # Independence in the symplectic case

Each crossing contributes a minus sign under odd evaluation. As every
canonical matching is a sequence of insertions, its image is still a
nonzero multiple of the corresponding basis vector in the partition
category. In characteristic two we use the unsigned evaluation directly.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory PartitionDiagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] (t : k) {x : Bool} {l m : List Bool}

namespace Skew
variable [NeZero (2:k)]
local notation "F" => evaluateOdd t
local notation "S" => some (-1:k)

omit [NeZero (2:k)] in
private theorem tensor_smul {A B C D : Row t} (f : A ⟶ B) (r : k) (g : C ⟶ D) :
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, MonoidalCategory.tensorHom_def]

theorem eval_push (p : Insert x l m) :
    ∃ c : k, c ≠ 0 ∧ (F).map (p.push t S) ≫ (wordIso t m).hom =
      c • (((strandIso t x).hom ⊗ₘ (wordIso t l).hom) ≫ p.slide (-t)) := by
  induction p with
  | here l =>
    refine ⟨1, one_ne_zero, ?_⟩
    have h : (Insert.here (x := x) l).slide (-t) = 𝟙 (point (-t) ⊗ placeRow (-t) l) := rfl
    rw [Insert.push, CategoryTheory.Functor.map_id, Category.id_comp, wordIso_cons,
      h, Category.comp_id, one_smul]
  | there y p ih =>
    obtain ⟨c, hc, H⟩ := ih
    refine ⟨-1 * c, mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hc, ?_⟩
    rw [Insert.push, Functor.map_comp, map_exchange, map_left, Category.assoc, wordIso_cons,
      whiskerLeft_comp_tensorHom, H, tensor_smul, Linear.smul_comp, Linear.comp_smul,
      ← tensorHom_comp_whiskerLeft, exchange_tensor_assoc, wordIso_cons, Insert.slide_there,
      mul_smul]

theorem eval_value (a : Matching (dualColor S) l) :
    ∃ c : k, c ≠ 0 ∧ (F).map (a.value t S) ≫ (wordIso t l).hom = c • a.rowMap (-t) := by
  induction a with
  | nil =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul, Matching.value, CategoryTheory.Functor.map_id, Category.id_comp]
    have e : (Matching.nil (d := dualColor S)).pattern = graph (Equiv.refl Empty) :=
      Setoid.ext fun i => by cases i <;> contradiction
    rw [Matching.rowMap, e]
    rfl
  | @pair x l m p a ih =>
    obtain ⟨c, hc, H⟩ := eval_push t p
    obtain ⟨d, hd, D⟩ := ih
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    rw [Matching.value, fork, Functor.map_comp, Functor.map_comp, map_create, map_left,
      Category.assoc, Category.assoc, wordIso_cons, whiskerLeft_comp_tensorHom,
      H, tensor_smul, Linear.comp_smul, Linear.comp_smul, ← tensorHom_comp_whiskerLeft,
      ← Category.assoc _ _ (_ ◁ _), ← Category.assoc _ _ (_ ◁ _), create_tensor,
      map_cup, D, tensor_smul, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, Category.assoc, attach_slide, juxtapose_pair, mul_smul]
    exact congrArg (fun f : empty (-t) ⟶ placeRow (-t) (x :: m) => c • d • f)
      ((λ_ (empty (-t))).inv_hom_id_assoc ((Matching.pair x p a).rowMap (-t)))

end Skew

theorem Matching.skew_linearIndependent (l : List Bool) :
    LinearIndependent k (Matching.value t (some (-1)) (l := l)) := by
  by_cases h : (2:k) = 0
  · apply Matching.value_linearIndependent
    intro _
    change (-1:k) = 1
    exact neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two, h])
  let : NeZero (2:k) := ⟨h⟩
  let G := Skew.evaluateOdd t
  apply LinearIndependent.of_comp ((Linear.rightComp k (G.obj (𝟙_ _)) (Skew.wordIso t l).hom).comp
    (G.mapLinearMap k (X := 𝟙_ _) (Y := word t (some (-1)) l)))
  let d := dualColor (some (-1:k))
  change LinearIndependent k (fun a : Matching d l =>
    (Skew.evaluateOdd t).map (a.value t (some (-1))) ≫ (Skew.wordIso t l).hom)
  choose c nz eq using fun a : Matching d l => Skew.eval_value t a
  simp_rw [eq]
  have hi : LinearIndependent k (fun a : Matching d l => a.rowMap (-t)) :=
    (Finsupp.linearIndependent_single_one (R := k) (ι := Setoid (Empty ⊕ Places l))).comp
      (pattern (d := d) (l := l)) pattern_injective
  exact hi.units_smul (fun a => Units.mk0 (c a) (nz a))

end CatLib.OrientedBrauer
