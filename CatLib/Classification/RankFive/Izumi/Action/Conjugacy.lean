/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:50:31 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.Marked
public import CatLib.FusionCategory.FusionMultiplicity.LineComparison
public import CatLib.FusionCategory.FusionMultiplicity.LineScalar

/-! # Uniqueness of an involution lifting inversion

Composing a lift with the standard reflection fixes all labels. On the
six-dimensional vertex, the lift is therefore represented by a copy
symmetry followed by the standard reflection. Its square is scalar
because the composite functor is monoidally isomorphic to the identity.
The conjugating symmetry also preserves the full recoupling tensor.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory CyclicTwo CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

theorem CyclicTwo.flip_square (C : Type*) [Category* C] [MonoidalCategory C]
    [CategoricalGroupAction Two C] [MonoidalGroupAction Two C] :
    MonoidallyIsomorphic (act C flip ⋙ act C flip) (𝟭 C) := by
  have t : MonoidallyIsomorphic (act C flip ⋙ act C flip) (act C (flip * flip)) :=
    ⟨mulIso C flip flip,inferInstance⟩
  rw [flip_sq] at t
  exact t.trans ⟨oneIso Two C,inferInstance⟩

namespace IzumiXu.Action
open Galois Matrix
variable (σ : ℂ ≃+* ℂ)

/-- An involutive lift of inversion is conjugate by a tensor
autoequivalence to the standard reflection. -/
theorem conjugacy (F : Space .six σ ⥤ Space .six σ)
    [F.Monoidal] [F.Linear ℂ] [F.IsEquivalence]
    (lines : ∀ a, Nonempty (F.obj (line .six σ a) ≅ line .six σ (dual a)))
    (square : MonoidallyIsomorphic (F ⋙ F) (𝟭 _)) :
    ∃ (E : Space .six σ ≌ Space .six σ)
      (_ : E.functor.Monoidal) (_ : E.functor.Linear ℂ),
      MonoidallyIsomorphic (F ⋙ E.functor) (E.functor ⋙ (act (Space .six σ) flip)) := by
  let := F.additive_of_preserves_binary_products
  let := (act (Space .six σ) flip).additive_of_preserves_binary_products
  have fixed : ∀ a, Nonempty ((F ⋙ (act (Space .six σ) flip)).obj (line .six σ a) ≅ line .six σ a) := by
    obtain ⟨j,_⟩ := carries_flip σ
    intro a
    exact ⟨(act (Space .six σ) flip).mapIso (lines a).some ≪≫ j (dual a) ≪≫
      eqToIso (congrArg (line .six σ) (involutive a))⟩
  obtain ⟨U,h,m⟩ := marked σ (F ⋙ (act (Space .six σ) flip)) fixed
  let R := (F ⋙ (act (Space .six σ) flip)) ⋙ (act (Space .six σ) flip)
  have r : MonoidallyIsomorphic R F :=
    ((MonoidallyIsomorphic.assoc F (act (Space .six σ) flip) (act (Space .six σ) flip)).trans
      ((flip_square (Space .six σ)).whiskerLeft F)).trans (.rightUnitor F)
  have s : MonoidallyIsomorphic (R ⋙ R) (𝟭 _) :=
    ((r.whiskerRight R).trans (r.whiskerLeft F)).trans square
  let A := block (U.map σ) * reversal
  have p : (coefficients .six σ).Carries R dual (marks A) :=
    (m.comp (carries_flip σ)).congr rfl (fun a b c => marks_mul _ _ a b c)
  have t : (coefficients .six σ).Carries (R ⋙ R) id (marks (A^2)) :=
    (p.comp p).congr (funext involutive) (fun a b c => by rw [marks_dual,marks_mul,sq])
  obtain ⟨z,hz⟩ := t.scalar_of_iso s 3 3 3 (by decide)
  rw [marks_heavy] at hz
  obtain ⟨V,hv,v⟩ := conjugate_block σ h ⟨z,hz⟩
  obtain ⟨E,mE,lE,f⟩ := realize σ hv
  let := E.functor.additive_of_preserves_binary_products
  refine ⟨E,mE,lE,(r.symm.whiskerRight E.functor).trans ?_⟩
  apply (p.comp f).compare
  refine (f.comp (carries_flip σ)).congr rfl ?_
  intro a b c
  simp only [id_eq,marks_dual,A]
  rw [marks_mul,marks_mul,v]

end IzumiXu.Action
end CatLib
