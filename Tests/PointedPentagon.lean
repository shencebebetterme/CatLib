/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:56:32 +08:00
-/
import CatLib.TwoCategory.Pointed.Pentagon.Fibres
import CatLib.TwoCategory.Pointed.Pentagon.Lift
import CatLib.TwoCategory.Pointed.Pattern

/-! # Client checks for pointed scalar skeletons

These tests include the nontrivial twist of the Klein four group
and the exact subgroup test for its monoidal inclusions.
-/

noncomputable section
namespace CatLib.TwoCategory.Pointed.Pentagon
open CategoryTheory
open scoped Pseudofunctor.StrongTrans

section General
variable {G H A : Type*} [Group G] [Group H] [CommGroup A]
  {π : G → G → G → G → A}

example (h : IsFourCocycle π) (n : Normalized π) :
    (Model.twist h n).scalar = π := rfl

example (π : G → G → G → G → A) :
    Coherent (pentagonator π) ↔ IsFourCocycle π := coherent_iff _

example (M N : Model G A) (j : G → G → G → A)
    (h : ∀ a b c d, M.scalar a b c d = N.scalar a b c d * fourCoboundary j a b c d) :
    MonoidalBiequivalence M N :=
  MonoidalBiequivalence.ofCoboundary j h

example (M : Model G A) (N : Model H A) (e : G ≃* H)
    (F : Gauge M N e.toMonoidHom) : TwoCategory.Biequivalence (Vertex H A) (Vertex G A) :=
  (MonoidalBiequivalence.ofGauge e F).inverse.underlying

example (M : Model G A) (S : Subgroup G) (t : Trivialization M.scalar S) :
    Trivialization.ofInclusion t.inclusion = t :=
  (Trivialization.inclusionEquiv M S).left_inv t

end General

section KleinExamples
variable (k : Type) [Field k] [CharZero k]

private def kleinModel : Model Klein kˣ :=
  Model.twist (Binary.cocycle k) (Binary.normalized k)

example : ¬ Nonempty (MonoidalBiequivalence (kleinModel k) (Model.trivial Klein kˣ)) :=
  fun h => Binary.twist_nontrivial k ((equivalent_trivial_iff _).mp h)

example [IsAlgClosed k] (S : Subgroup Klein) :
    Nonempty (Gauge (Model.trivial S kˣ) (kleinModel k) S.subtype) ↔ S ≠ ⊤ :=
  (Trivialization.inclusionEquiv (kleinModel k) S).symm.nonempty_congr.trans
    (Binary.boundary_iff k S)

end KleinExamples

#print axioms gray
#print axioms tensor_inverse
#print axioms pentagonator
#print axioms coherent_iff
#print axioms unital_iff
#print axioms pentagonator_coefficient
#print axioms normalized_representative
#print axioms Comparison.coherent_iff
#print axioms normal_eq_relabel
#print axioms tensorator_unique
#print axioms Gauge.comp_inverse
#print axioms Gauge.inverse_comp
#print axioms Gauge.ofRaw_scalar
#print axioms MonoidalBiequivalence.ofCoboundary
#print axioms MonoidalBiequivalence.comp
#print axioms gaugeClasses
#print axioms classification
#print axioms classification_cochains
#print axioms equivalent_trivial_iff
#print axioms trivialization_iff
#print axioms Trivialization.inclusionEquiv
#print axioms inclusion_iff
#print axioms change_iff
#print axioms liftClasses
#print axioms subgroupClasses

end CatLib.TwoCategory.Pointed.Pentagon
