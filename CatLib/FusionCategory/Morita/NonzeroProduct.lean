/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:27:37 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RightTranslations
public import CatLib.TensorCategory.Module.RelativeDeligneDominance

/-! # Nonzero objects in relative products of invertible bimodules

In an indecomposable semisimple module category, every nonzero `m` generates
all simples as quotients of translates `X ⊙ₗ m`. Consequently the balanced
product `M ⊠_D N → P` of invertible bimodules cannot kill a pair of nonzero
objects. This uses only the left outer action and balancing over `D`.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§§3–4, on relative tensor products and invertible bimodule categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u

namespace IsIndecomposableSemisimpleAction
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Abelian M]
    [MonoidalLeftAction C M] (h : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ m : M, IsFiniteSemisimple m) {m : M} (hm : ¬ IsZero m)
include h ss hm

/-- Any nonzero `m` generates each simple `j` as a quotient of some `X ⊙ₗ m`. -/
theorem exists_translate_epi_of_not_isZero (j : SimpleClass M) :
    ∃ (X : C) (p : X ⊙ₗ m ⟶ j.rep), Epi p := by
  obtain ⟨n,v,⟨e⟩⟩ := (ss m).exists_rep_decomposition
  have ne : Nonempty (Fin n) := by
    by_contra empty
    apply hm
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono e.hom).mp
    apply biproduct.hom_ext
    intro i
    exact (empty ⟨i⟩).elim
  obtain ⟨i⟩ := ne
  obtain ⟨X,p,ep⟩ := h.exists_translate_epi ss (v i) j
  let q := e.hom ≫ biproduct.π (fun t => (v t).rep) i
  let := (ss m).isSplitEpi q
  exact ⟨X, (actionLeft M X).map q ≫ p, inferInstanceAs (Epi ((actionLeft M X).map q ≫ p))⟩

/-- An additive functor killing all `X ⊙ₗ m` for a nonzero `m` vanishes everywhere.
No module structure is required on the target. -/
theorem isZero_of_isZero_translates {P : Type*} [Category* P] [Abelian P]
    (F : M ⥤ P) [F.Additive] (z : ∀ X : C, IsZero (F.obj (X ⊙ₗ m))) (a : M) :
    IsZero (F.obj a) := by
  rw [IsZero.iff_id_eq_zero]
  apply Semisimple.map_ext_simple F (ss a)
  intro j f
  obtain ⟨X,p,hp⟩ := h.exists_translate_epi_of_not_isZero ss hm j
  let := (ss _).isSplitEpi p
  exact (IsZero.of_epi (F.map p) (z X)).eq_of_src _ _

end IsIndecomposableSemisimpleAction

namespace BalancedBifunctor
variable {C D M N P : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
    [Category* M] [Category* N] [Category* P] [Abelian M] [Abelian N] [Abelian P]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalLeftAction C P] [∀ X : C, (actionLeft P X).Additive]
    (B : BalancedBifunctor D M N P) [∀ n, (B.first n).LeftLinear C]
    [∀ n, (B.first n).Additive] [∀ m, (B.second m).Additive]

/-- For indecomposable actions, if `B(m,n) = 0` with both inputs nonzero,
then `B` vanishes. Left linearity propagates vanishing across `M` and
`B(m · d,n) ≅ B(m,d · n)` then propagates it across `N`. -/
theorem isZero_of_isZero_pair
    (ssM : ∀ a : M, IsFiniteSemisimple a) (ssN : ∀ b : N, IsFiniteSemisimple b)
    (irrM : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (irrN : IsIndecomposableSemisimpleAction (C := D) (M := N))
    {m : M} {n : N} (hm : ¬ IsZero m) (hn : ¬ IsZero n) (z : IsZero (B.toFunctor.obj (m,n)))
    (a : M) (b : N) : IsZero (B.toFunctor.obj (a,b)) := by
  have first_zero (x : M) : IsZero ((B.first n).obj x) := by
    refine irrM.isZero_of_isZero_translates ssM hm (B.first n) (fun X => ?_) x
    exact ((actionLeft P X).map_isZero z).of_iso (Functor.LeftLinear.μₗIso (B.first n) X m).symm
  refine irrN.isZero_of_isZero_translates ssN hn (B.second a) (fun d => ?_) b
  exact (first_zero (a ⊙ᵣ d)).of_iso (B.balance a d n).symm

end BalancedBifunctor

variable {k : Type u} [Field k] {C D E : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [Category.{u} E] [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C E}

namespace FiniteSemisimpleBimoduleCategory.HasInverse

/-- Invertibility forces the simple objects of `M` to form a single left orbit. -/
theorem indecomposable (h : M.HasInverse) :
    IsIndecomposableSemisimpleAction (C := C) (M := M.carrier) := by
  obtain ⟨_,⟨p⟩⟩ := h
  exact p.indecomposable

/-- The inverse equations rule out `M = 0`. In fact `M` contains a simple object. -/
theorem nonempty_simples (h : M.HasInverse) : Nonempty (SimpleClass M.carrier) := by
  obtain ⟨_,⟨p⟩⟩ := h
  exact p.nonempty_simples

/-- An invertible bimodule category contains a nonzero object `m`. -/
theorem exists_nonzero (h : M.HasInverse) : ∃ m : M.carrier, ¬ IsZero m := by
  obtain ⟨i⟩ := h.nonempty_simples
  exact ⟨i.rep, Simple.not_isZero _⟩

end FiniteSemisimpleBimoduleCategory.HasInverse

namespace BimoduleTensorProduct
attribute [local instance] FiniteSemisimpleBimoduleCategory.linearModule

private theorem additive {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) (h : PreservesFiniteColimits F) : F.Additive := by
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact F.additive_of_preservesBinaryBiproducts

/-- Nonvanishing only needs indecomposability of the two left actions
and one nonzero object in `P`. Restriction to pure tensors detects the
identity transformation of `𝟭 P` by the universal property. -/
theorem not_isZero_of_indecomposable
    (T : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier)
    (irrM : IsIndecomposableSemisimpleAction (C := C) (M := M.carrier))
    (irrN : IsIndecomposableSemisimpleAction (C := D) (M := N.carrier))
    (nzP : ∃ a : P.carrier, ¬ IsZero a)
    {m : M.carrier} {n : N.carrier} (hm : ¬ IsZero m) (hn : ¬ IsZero n) :
    ¬ IsZero (T.tensor.obj.toFunctor.obj (m,n)) := by
  intro z
  let (x : N.carrier) : (T.tensor.obj.first x).LeftLinear C := T.outer.leftLinear x
  let (x : N.carrier) : (T.tensor.obj.first x).Additive :=
    additive _ (T.tensor.property.1 x).1
  let (x : M.carrier) : (T.tensor.obj.second x).Additive :=
    additive _ (T.tensor.property.2 x).1
  have vanishes := T.tensor.obj.isZero_of_isZero_pair M.semisimple N.semisimple
    irrM irrN hm hn z
  obtain ⟨a,ha⟩ := nzP
  have eq : 𝟙 (𝟭 P.carrier) = 0 :=
    T.toRelativeDeligneTensorProduct.natTrans_ext (fun x y => (vanishes x y).eq_of_src _ _)
  exact ha ((IsZero.iff_id_eq_zero _).mpr (NatTrans.congr_app eq a))

/-- The product `M ⊠_D N ≃ P` between invertible bimodules sends nonzero
objects `m,n` to a nonzero object of `P`. -/
theorem not_isZero (T : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier)
    (hM : M.HasInverse) (hN : N.HasInverse) (hP : P.HasInverse)
    {m : M.carrier} {n : N.carrier} (hm : ¬ IsZero m) (hn : ¬ IsZero n) :
    ¬ IsZero (T.tensor.obj.toFunctor.obj (m,n)) :=
  T.not_isZero_of_indecomposable hM.indecomposable hN.indecomposable hP.exists_nonzero hm hn

/-- An exterior tensor in a product of invertible bimodules vanishes
exactly when one of its factors vanishes. -/
theorem isZero_iff (T : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier)
    (hM : M.HasInverse) (hN : N.HasInverse) (hP : P.HasInverse)
    {m : M.carrier} {n : N.carrier} :
    IsZero (T.tensor.obj.toFunctor.obj (m,n)) ↔ IsZero m ∨ IsZero n := by
  refine ⟨fun z => or_iff_not_imp_left.mpr fun hm => Classical.byContradiction fun hn =>
    T.not_isZero hM hN hP hm hn z, ?_⟩
  rintro (hm | hn)
  · let : (T.tensor.obj.first n).Additive := additive _ (T.tensor.property.1 n).1
    exact (T.tensor.obj.first n).map_isZero hm
  · let : (T.tensor.obj.second m).Additive := additive _ (T.tensor.property.2 m).1
    exact (T.tensor.obj.second m).map_isZero hn

end BimoduleTensorProduct
end CatLib
