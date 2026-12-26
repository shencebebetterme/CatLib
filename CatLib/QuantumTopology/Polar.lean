/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:43:32 +08:00
-/
module

public import CatLib.QuantumTopology.CStarTensor
import Canon.TensorCat.Unitary.CStarTensor.Proofs

/-! # Unitary and positive monoidal representatives

In the semisimple polar decomposition one can specify the positive part up to
monoidal isomorphism. The unitary part is essentially surjective by unitary
isomorphisms. No bound on the number of simple classes is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory MonoidalCategory Functor.Monoidal
open QuantumTopology CStarCategory
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [Abelian C] [Linear ℂ C] [CStarCategory C] [Abelian D] [Linear ℂ D] [CStarCategory D]

/-- A positive autoequivalence can be represented on the identity functor
with both directions of its tensorator positive. -/
def PositiveRepresentative (P : D ⥤ D) [P.Monoidal] : Prop :=
  ∃ (M : (𝟭 D).Monoidal) (i : P ≅ 𝟭 D),
    (∀ X Y : D, Positive (@μIso D _ _ D _ _ (𝟭 D) M X Y).hom ∧ Positive (@μIso D _ _ D _ _ (𝟭 D) M X Y).inv) ∧
    @NatTrans.IsMonoidal _ _ _ _ _ _ P (𝟭 D) i.hom _ M.toLaxMonoidal

theorem positiveRepresentative_iff (P : D ⥤ D) [P.Monoidal] :
    letI := tensorDagger D
    TensorCat.IsPositiveMonoidalAutoequivalence P ↔ PositiveRepresentative P := by
  let := tensorDagger D
  constructor
  · rintro ⟨M,h,i,t⟩
    refine ⟨M,i,fun X Y => ?_,t⟩
    have p : Positive (@μIso D _ _ D _ _ (𝟭 D) M X Y).hom := h X Y
    exact ⟨p,p.inv⟩
  · rintro ⟨M,i,h,t⟩
    exact ⟨M,fun X Y => (h X Y).1,i,t⟩

theorem polar_representatives
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [UnitaryMonoidalCategory C]
    [MonoidalPreadditive D] [MonoidalLinear ℂ D] [UnitaryMonoidalCategory D]
    [LocallyFinite ℂ C] [LocallyFinite ℂ D]
    (s : ∀ X : C, IsFiniteSemisimple X) (t : ∀ Y : D, IsFiniteSemisimple Y)
    (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    ∃ (G : C ⥤ D) (_ : G.Monoidal) (P : D ⥤ D) (_ : P.Monoidal) (i : F ≅ G ⋙ P),
      G.Additive ∧ G.Linear ℂ ∧ G.IsEquivalence ∧ IsUnitary G ∧ UnitaryEssSurj G ∧
      P.IsEquivalence ∧ PositiveRepresentative P ∧ NatTrans.IsMonoidal i.hom := by
  let := tensorDagger C
  let := tensorDagger D
  let := isCStarTensor C
  let := isCStarTensor D
  let := semisimpleCStar C s
  let := semisimpleCStar D t
  obtain ⟨G,m,P,n,i,u,p,h⟩ :=
    (TensorCat.semisimpleCStarTensor_polarDecomposition_proved (C := C) (D := D)).1 F
  obtain ⟨a,l,e,b,r⟩ := (unitaryEquivalence_iff G).mp u
  have q := (positiveRepresentative_iff P).mp p
  refine ⟨G,m,P,n,i,a,l,e,b,r,?_,q,h⟩
  obtain ⟨_,j,_⟩ := q
  exact Functor.isEquivalence_of_iso j.symm

end CatLib.Unitary
