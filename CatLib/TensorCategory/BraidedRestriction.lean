/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:52:26 +08:00
-/
module

public import CatLib.TensorCategory.Trivializable

/-! # Restriction of braided symmetries along tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [CommSemiring k] {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] (I : C ⥤ D) [I.Monoidal]

/-- The square with horizontal arrows `I` commutes up to a monoidal isomorphism. -/
def Restricts (a : BraidedAutEquivClass k D) (b : BraidedAutEquivClass k C) : Prop :=
  ∃ F : LinearBraidedEquivalence k D D, ∃ G : LinearBraidedEquivalence k C C,
    of F = a ∧ of G = b ∧ MonoidallyIsomorphic (I ⋙ F.equiv.functor) (G.equiv.functor ⋙ I)

theorem restricts_of_iff (F : LinearBraidedEquivalence k D D)
    (G : LinearBraidedEquivalence k C C) :
    Restricts I (of F) (of G) ↔ MonoidallyIsomorphic (I ⋙ F.equiv.functor) (G.equiv.functor ⋙ I) := by
  refine ⟨?_,fun t => ⟨_,_,rfl,rfl,t⟩⟩
  rintro ⟨F',G',e,f,h⟩
  have p : MonoidallyIsomorphic F'.equiv.functor F.equiv.functor := of_eq_iff.mp e
  have q : MonoidallyIsomorphic G'.equiv.functor G.equiv.functor := of_eq_iff.mp f
  exact (p.symm.whiskerLeft I).trans (h.trans (q.whiskerRight I))

theorem restricts_one_iff (a : BraidedAutEquivClass k D) :
    Restricts I a 1 ↔ a ∈ trivialOn k I := by
  induction a using Quotient.inductionOn with
  | _ F =>
    change Restricts I (of F) 1 ↔ of F ∈ trivialOn k I
    rw [show (1 : BraidedAutEquivClass k C) = of LinearBraidedEquivalence.refl from rfl,
      restricts_of_iff,mem_trivialOn]
    have u : MonoidallyIsomorphic (𝟭 C ⋙ I) I :=
      ⟨I.leftUnitor, inferInstanceAs (NatTrans.IsMonoidal I.leftUnitor.hom)⟩
    exact ⟨fun h => h.trans u,fun h => h.trans u.symm⟩

variable {I} {a a' : BraidedAutEquivClass k D} {b b' : BraidedAutEquivClass k C}
open MonoidallyIsomorphic

theorem Restricts.mul (h : Restricts I a b) (t : Restricts I a' b') :
    Restricts I (a * a') (b * b') := by
  obtain ⟨F,G,rfl,rfl,h⟩ := h
  obtain ⟨S,T,rfl,rfl,t⟩ := t
  rw [of_mul,of_mul,restricts_of_iff]
  exact (assoc I S.equiv.functor F.equiv.functor).symm.trans <|
    (t.whiskerRight _).trans <| (assoc _ _ _).trans <|
    (h.whiskerLeft _).trans (assoc _ _ _).symm

theorem Restricts.inv (h : Restricts I a b) : Restricts I a⁻¹ b⁻¹ := by
  obtain ⟨F,G,rfl,rfl,h⟩ := h
  rw [← of_symm,← of_symm,restricts_of_iff]
  let := F.equiv.inverseMonoidal
  let := G.equiv.inverseMonoidal
  have u : MonoidallyIsomorphic (𝟭 C ⋙ I) I :=
    ⟨I.leftUnitor, inferInstanceAs (NatTrans.IsMonoidal I.leftUnitor.hom)⟩
  have t : MonoidallyIsomorphic I (G.equiv.inverse ⋙ I ⋙ F.equiv.functor) :=
    u.symm.trans <| ((counit G.equiv).symm.whiskerRight I).trans <|
    (assoc _ _ _).trans (h.symm.whiskerLeft _)
  exact (t.whiskerRight F.equiv.inverse).trans <| (assoc _ _ _).trans <|
    (((assoc _ _ _).trans (((unit F.equiv).symm.whiskerLeft I).trans
      (rightUnitor I))).whiskerLeft _)

theorem Restricts.unique [I.Full] [I.Faithful] (h : Restricts I a b) (t : Restricts I a b') :
    b = b' := by
  obtain ⟨F,G,rfl,rfl,h⟩ := h
  obtain ⟨H,K,e,rfl,t⟩ := t
  have u : MonoidallyIsomorphic H.equiv.functor F.equiv.functor := of_eq_iff.mp e
  exact of_eq_iff.mpr (cancel I (h.symm.trans ((u.symm.whiskerLeft I).trans t)))

end CatLib.BraidedAutEquivClass
