/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:02:48 +08:00
-/
module

public import CatLib.FusionCategory.Morita.CenterTranslation
public import CatLib.TensorCategory.Module.CentralProduct

/-!
# Multiplication of invertible interfaces and transport on centers

For a relative product `P ≃ M ⊠_D N` of invertible bimodules, the
left-to-right transport satisfies `F_P ≅ F_M ⋙ F_N`. Taking inverses
gives a multiplicative map on bimodule classes. A homomorphism on classes
may be specified by the product relation, without choosing associators
for relative products, or even a global multiplication operation.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u v
section

variable {k : Type*} [Field k] {C D E : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]

namespace InvertibleBimoduleClass

/-- `IsProduct x y z` means that representatives admit a relative tensor
product `M ⊠_D N ≃ P` with its two outer actions and balanced universal property. -/
def IsProduct (x : InvertibleBimoduleClass.{u,v} k C D)
    (y : InvertibleBimoduleClass.{u,v} k D E)
    (z : InvertibleBimoduleClass.{u,v} k C E) : Prop :=
  ∃ (M : InvertibleBimoduleRepresentative.{u,v} k C D)
    (N : InvertibleBimoduleRepresentative.{u,v} k D E)
    (P : InvertibleBimoduleRepresentative.{u,v} k C E),
    of M = x ∧ of N = y ∧ of P = z ∧ Nonempty
      (BimoduleTensorProduct.{v,u} k C D E M.val.carrier N.val.carrier P.val.carrier)

/-- A relative product of representatives witnesses multiplication of their classes. -/
theorem isProduct_of {M : InvertibleBimoduleRepresentative.{u,v} k C D}
    {N : InvertibleBimoduleRepresentative.{u,v} k D E}
    {P : InvertibleBimoduleRepresentative.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.val.carrier N.val.carrier P.val.carrier) :
    IsProduct (of M) (of N) (of P) :=
  ⟨M, N, P, rfl, rfl, rfl, ⟨T⟩⟩

/-- Right tensoring with the regular bimodule preserves an invertible interface. -/
theorem isProduct_regular (x : InvertibleBimoduleClass.{u,v} k C D) :
    IsProduct x (regular k D) x := by
  refine Quotient.inductionOn x fun M => ?_
  exact ⟨M, ⟨_, FiniteSemisimpleBimoduleCategory.regular_hasInverse⟩, M, rfl, rfl, rfl,
    ⟨M.val.regularRightProduct⟩⟩

/-- A system of invertible bimodule classes with products `c(g) ⊠ c(h) ≃ c(gh)`.
This condition requires no choices of coherent product isomorphisms. -/
def IsMultiplicative {G : Type*} [Mul G] (c : G → InvertibleBimoduleClass.{u,v} k C C) : Prop :=
  ∀ g h, IsProduct (c g) (c h) (c (g * h))

/-- A family of representatives with relative products in the prescribed
degrees gives a multiplicative family of classes. -/
theorem isMultiplicative_of {G : Type*} [Mul G]
    (M : G → InvertibleBimoduleRepresentative.{u,v} k C C)
    (p : ∀ g h, Nonempty (BimoduleTensorProduct.{v,u} k C C C (M g).val.carrier
      (M h).val.carrier (M (g * h)).val.carrier)) :
    IsMultiplicative (fun g => of (M g)) :=
  fun g h => ⟨M g, M h, M (g * h), rfl, rfl, rfl, p g h⟩

/-- The constant system `M_g = C` is multiplicative. -/
theorem regular_multiplicative {G : Type*} [Mul G] :
    IsMultiplicative (fun _ : G => regular k C) :=
  fun _ _ => isProduct_regular _

end InvertibleBimoduleClass
end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C D E : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]

/-- Multiplicativity for actual braided equivalences. The proof identifies
the left and right central translations on the relative tensor product. -/
theorem BimoduleTensorProduct.centerEquivalence_isomorphic
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C E}
    (T : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier)
    (a : M.HasInverse) (b : N.HasInverse) (d : P.HasInverse) :
    d.centerEquivalence.Isomorphic (a.centerEquivalence.trans b.centerEquivalence) := by
  let (X : C) : PreservesFiniteColimits (MonoidalLeftAction.actionLeft P.carrier X) := (P.leftBy X).1
  let (X : C) : (MonoidalLeftAction.actionLeft P.carrier X).Linear k := (P.leftBy X).2
  let (Y : E) : PreservesFiniteColimits (MonoidalRightAction.actionRight P.carrier Y) := (P.rightBy Y).1
  let (Y : E) : (MonoidalRightAction.actionRight P.carrier Y).Linear k := (P.rightBy Y).2
  exact (d.isomorphic_iff_translation
    (a.centerEquivalence.equiv.functor ⋙ b.centerEquivalence.equiv.functor)).mpr
    (T.exists_central_comparison a.translation b.translation)

namespace InvertibleBimoduleClass

/-- ENO multiplication on classes. Since the action transports from right
to left, `Φ(M ⊠ N) = Φ(M) * Φ(N)` in the standard composition convention. -/
theorem IsProduct.centerAction_eq {x y z : InvertibleBimoduleClass.{u+1,u} k C C}
    (t : IsProduct x y z) : z.centerAction = x.centerAction * y.centerAction := by
  obtain ⟨M, N, P, rfl, rfl, rfl, ⟨T⟩⟩ := t
  change (BraidedAutEquivClass.of P.property.centerEquivalence)⁻¹ =
    (BraidedAutEquivClass.of M.property.centerEquivalence)⁻¹ *
    (BraidedAutEquivClass.of N.property.centerEquivalence)⁻¹
  rw [← mul_inv_rev, BraidedAutEquivClass.of_mul]
  exact congrArg Inv.inv (BraidedAutEquivClass.of_eq_iff.mpr
    (T.centerEquivalence_isomorphic M.property N.property P.property))

/-- The group action on the center induced by a product-preserving family
of arbitrary invertible bimodule classes. -/
def IsMultiplicative.centerHom {G : Type*} [Monoid G]
    {c : G → InvertibleBimoduleClass.{u+1,u} k C C} (t : IsMultiplicative c) :
    G →* BraidedAutEquivClass k (Center C) where
  toFun g := (c g).centerAction
  map_one' := by
    have a := (t 1 1).centerAction_eq
    rw [one_mul] at a
    exact mul_left_cancel ((mul_one _).trans a).symm
  map_mul' g h := (t g h).centerAction_eq

@[simp] theorem IsMultiplicative.centerHom_apply {G : Type*} [Monoid G]
    {c : G → InvertibleBimoduleClass.{u+1,u} k C C} (t : IsMultiplicative c) (g : G) :
    t.centerHom g = (c g).centerAction := rfl

end InvertibleBimoduleClass
end CatLib
