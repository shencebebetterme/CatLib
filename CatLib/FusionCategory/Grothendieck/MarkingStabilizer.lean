/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:06:48 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.MarkingOrbits
public import CatLib.TensorCategory.TensorAutoequivalence
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Tensor autoequivalences and the stabilizer of a marking

The homomorphism from tensor autoequivalence classes to table automorphisms
has image the stabilizer of the marked class. Its kernel consists of
autoequivalences preserving every isomorphism class of simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.Realization
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe u v w u' v'

variable {k : Type w} [Field k] [IsAlgClosed k]
  {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}
variable (P : Realization.{u,v,w} k h)

section
variable (F : LinearTensorAutoequivalence k P.C)

/-- The permutation associated to a representative of an autoequivalence class. -/
def autPermutation : t.automorphisms := by
  let : F.functor.asEquivalence.functor.Monoidal := F.monoidal
  let : F.functor.asEquivalence.functor.Additive := F.additive
  let : F.functor.asEquivalence.functor.Linear k := F.linear
  exact P.labelPermutation P F.functor.asEquivalence

private theorem autPermutation_eq_iff (σ : t.automorphisms) :
    P.autPermutation F = σ ↔
      ∀ i, Nonempty (F.functor.obj (P.labels i).rep ≅ (P.labels (σ.val i)).rep) := by
  let : F.functor.asEquivalence.functor.Monoidal := F.monoidal
  let : F.functor.asEquivalence.functor.Additive := F.additive
  let : F.functor.asEquivalence.functor.Linear k := F.linear
  exact P.labelPermutation_eq_iff P F.functor.asEquivalence σ

private theorem autPermutation_iso (i : Fin n) :
    Nonempty (F.functor.obj (P.labels i).rep ≅ (P.labels ((P.autPermutation F).val i)).rep) :=
  (P.autPermutation_eq_iff F _).mp rfl i

end

/-- The action of tensor autoequivalences on simple labels, factored through
monoidal natural isomorphism classes. -/
def labelHom : TensorAutEquivClass k P.C →* t.automorphisms where
  toFun := Quotient.lift P.autPermutation (by
    rintro F G ⟨e,_⟩
    exact (P.autPermutation_eq_iff F _).mpr
      (fun i => ⟨e.app _ ≪≫ (P.autPermutation_iso G i).some⟩))
  map_one' := by
    exact (P.autPermutation_eq_iff ⟨𝟭 P.C⟩ _).mpr fun _ => ⟨Iso.refl _⟩
  map_mul' x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro F G
    refine (P.autPermutation_eq_iff ⟨G.functor ⋙ F.functor⟩ _).mpr fun i => ?_
    exact ⟨F.functor.mapIso (P.autPermutation_iso G i).some ≪≫
      (P.autPermutation_iso F ((P.autPermutation G).val i)).some⟩

theorem labelHom_of_eq_iff (F : LinearTensorAutoequivalence k P.C) (σ : t.automorphisms) :
    P.labelHom (TensorAutEquivClass.of F) = σ ↔
      ∀ i, Nonempty (F.functor.obj (P.labels i).rep ≅ (P.labels (σ.val i)).rep) :=
  P.autPermutation_eq_iff F σ

theorem mem_labelHom_ker_iff (F : LinearTensorAutoequivalence k P.C) :
    TensorAutEquivClass.of F ∈ P.labelHom.ker ↔
      ∀ i : SimpleClass P.C, Nonempty (F.functor.obj i.rep ≅ i.rep) := by
  rw [MonoidHom.mem_ker,labelHom_of_eq_iff]
  exact (P.labels.surjective.forall (p := fun i => Nonempty (F.functor.obj i.rep ≅ i.rep))).symm

/-- A label permutation lies in the stabilizer if and only if it comes from
a tensor autoequivalence class. -/
theorem labelHom_range :
    P.labelHom.range = MulAction.stabilizer t.automorphisms (Quotient.mk (markedSetoid k h) P) := by
  ext σ
  rw [mem_stabilizer_iff]
  constructor
  · rintro ⟨x,rfl⟩
    refine Quotient.inductionOn x ?_
    intro F
    exact ⟨F.functor.asEquivalence,F.linear,⟨F.monoidal⟩,(P.labelHom_of_eq_iff F _).mp rfl⟩
  · rintro ⟨E,l,⟨m⟩,w⟩
    let := E.functor.additive_of_preserves_binary_products
    let F : LinearTensorAutoequivalence k P.C := ⟨E.functor⟩
    exact ⟨TensorAutEquivClass.of F,(P.labelHom_of_eq_iff F σ).mpr w⟩

/-- Quotienting out the autoequivalences that fix all simple classes gives
exactly the stabilizer of the marked class. -/
def quotientKerEquivStabilizer :
    TensorAutEquivClass k P.C ⧸ P.labelHom.ker ≃*
      MulAction.stabilizer t.automorphisms (Quotient.mk (markedSetoid k h) P) :=
  (QuotientGroup.quotientKerEquivRange P.labelHom).trans
    (MulEquiv.subgroupCongr P.labelHom_range)

theorem card_fiber_eq_labelHom_index :
    Nat.card {y // forgetMarking k h y = Quotient.mk (tensorSetoid k h) P} =
      P.labelHom.range.index := by
  rw [P.labelHom_range,← forgetMarking_mk,card_fiber_eq_index]

theorem labelHom_surjective_iff :
    Function.Surjective P.labelHom ↔ ∀ σ, P.Carries P σ := by
  rw [← MonoidHom.range_eq_top,P.labelHom_range,Subgroup.eq_top_iff']
  exact forall_congr' (mem_stabilizer_iff k h P)

/-- The forgetful map is one-to-one precisely when all the label homomorphisms
are onto. -/
theorem forgetMarking_injective_iff_labelHom_surjective (k : Type w) [Field k] [IsAlgClosed k]
    (h : t.Laws unit dual) :
    Function.Injective (forgetMarking.{u,v} k h) ↔
      ∀ P : Realization.{u,v,w} k h, Function.Surjective P.labelHom :=
  (forgetMarking_injective_iff k h).trans (forall_congr' fun P => P.labelHom_surjective_iff.symm)

end CatLib.FusionTable.Realization
