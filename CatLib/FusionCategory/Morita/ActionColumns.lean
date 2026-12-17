/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:21:06 +08:00
-/
module

public import CatLib.FusionCategory.Morita.ActionAlgebra
public import CatLib.FusionCategory.Finiteness.ModuleTables
public import CatLib.FusionCategory.Finiteness.Functors
public import CatLib.TensorCategory.Module.BimodulePresentation
public import CatLib.LinearAlgebra.GramColumns

/-! # Counting algebra maps by columns of the free-module matrix

For a simple object n, two actions on n are isomorphic precisely when
they agree, by Schur's lemma. Thus a column with underlying object n
counts one actual unital algebra map into [n,n].
-/

@[expose] public section
noncomputable section

namespace CatLib.MixedGram
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj ModuleInternalHom Limits Matrix
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

open IntegralGram

variable (k : Type*) [Field k] [IsAlgClosed k] {C N : Type*} [Category* C] [FusionCategory k C] [Category* N] [Abelian N]
    [Linear k N] [MonoidalLeftAction C N] [LinearModuleCategory C N k]
    [FiniteAbelianCategory k N]
    (ss : ∀ n : N, IsFiniteSemisimple n)

/-- Free left modules give a nonnegative integral factorization of the
action matrix, recording their simple summands as columns. -/
theorem left_gram_factor {I : Type*} (g : I → SimpleClass N) (A : Mon C)
    (sep : IsSeparableAlgebraObject A.X) :
    let _ : PreservesFiniteColimits (actionLeft N A.X) := (actionLeft_exact A.X).2
    let _ := LeftActionModules.finiteAbelian k A.X sep ss
    let _ := SimpleClass.fintype k (LeftActionModules N A.X)
    ∃ F : Matrix I (SimpleClass (LeftActionModules N A.X)) ℤ,
      (∀ i j, (F * Fᵀ) i j = moduleActionMatrix k A.X (g i) (g j)) ∧
      ∀ i j, F i j = (Module.finrank k ((g i).rep ⟶ j.rep.A) : ℤ) := by
  let : PreservesFiniteColimits (actionLeft N A.X) := (actionLeft_exact A.X).2
  let := LeftActionModules.finiteAbelian k A.X sep ss
  let := SimpleClass.fintype k (LeftActionModules N A.X)
  let sem := LeftActionModules.semisimple N A.X k sep ss
  let T := leftActionMonad N A.X
  let L (i : I) := T.free.obj (g i).rep
  let F : Matrix I (SimpleClass (LeftActionModules N A.X)) ℤ := Matrix.of fun i j =>
    (Module.finrank k (j.rep ⟶ L i) : ℤ)
  refine ⟨F, ?_, ?_⟩
  · intro i j
    have adj : Module.finrank k (L i ⟶ L j) =
        Module.finrank k ((g i).rep ⟶ A.X ⊙ₗ (g j).rep) :=
      (LinearAdjunction.homEquiv k T.adj (g i).rep (L j)).finrank_eq.symm
    unfold moduleActionMatrix
    rw [← adj, Matrix.mul_apply]
    have eq := (sem (L j)).finrank_map_sum k (𝟭 _) (L i)
    simp only [Functor.id_obj] at eq
    rw [eq, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [F, Matrix.of_apply, transpose_apply, Nat.cast_mul,
      (sem (L i)).finrank_simple_swap k a, mul_comm]
  · intro i j
    change (Module.finrank k (j.rep ⟶ L i) : ℤ) = _
    rw [(sem (L i)).finrank_simple_swap k j]
    exact congrArg Nat.cast (LinearAdjunction.homEquiv k T.adj (g i).rep j.rep).finrank_eq.symm

variable {I : Type*} (g : I ≃ SimpleClass N) (r : I) (A : Mon C)

/-- An action on a fixed representative, viewed as a monad algebra. -/
def bundle (a : ModObj A.X (g r).rep) : LeftActionModules N A.X :=
  letI := a
  LeftActionModules.ofAction (g r).rep

omit [FiniteAbelianCategory k N] in
/-- Schur's lemma eliminates the change of basis on a fixed simple. -/
theorem action_eq_of_iso (a b : ModObj A.X (g r).rep)
    (e : bundle k g r A a ≅ bundle k g r A b) : a = b := by
  let u : (g r).rep ≅ (g r).rep := (leftActionMonad N A.X).forget.mapIso e
  obtain ⟨z, hz⟩ := endomorphism_simple_eq_smul_id k u.hom
  have nz : z ≠ 0 := by
    intro h
    rw [h, zero_smul] at hz
    exact (id_nonzero (g r).rep) (by rw [← u.hom_inv_id, ← hz, zero_comp])
  have eq : (actionLeft N A.X).map u.hom ≫ b.smul = a.smul ≫ u.hom := e.hom.h
  rw [← hz, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id] at eq
  exact action_ext _ _ (smul_right_injective _ nz eq.symm)

omit [IsAlgClosed k] [FiniteAbelianCategory k N] in
private theorem bundle_simple (a : ModObj A.X (g r).rep) :
    let _ : PreservesFiniteColimits (actionLeft N A.X) := (actionLeft_exact A.X).2
    Simple (bundle k g r A a) := by
  let : PreservesFiniteColimits (actionLeft N A.X) := (actionLeft_exact A.X).2
  let T := leftActionMonad N A.X
  let : Simple (T.forget.obj (bundle k g r A a)) := inferInstanceAs (Simple (g r).rep)
  exact T.forget.simple_of_simple_obj _

omit [IsAlgClosed k] [Linear k N] [LinearModuleCategory C N k] [FiniteAbelianCategory k N] in
private theorem bundle_transport (P : LeftActionModules N A.X) (u : P.A ≅ (g r).rep) :
    ∃ a, Nonempty (P ≅ bundle k g r A a) := by
  let := LeftActionModules.action P
  let : IsMonHom (Iso.refl A.X).hom := inferInstanceAs (IsMonHom (𝟙 A.X))
  let a := ModObj.ofIso (Iso.refl A.X) u
  refine ⟨a, ⟨Monad.Algebra.isoMk u ?_⟩⟩
  change A.X ⊴ₗ u.hom ≫ (𝟙 A.X ⊙ₗₘ u.inv) ≫ P.a ≫ u.hom = P.a ≫ u.hom
  rw [id_actionHom, ← actionHomRight_comp_assoc, Iso.hom_inv_id, actionHomRight_id,
    Category.id_comp]

variable [DecidableEq I]
variable (sep : IsSeparableAlgebraObject A.X)
    (F : Matrix I (SimpleClass (LeftActionModules N A.X)) ℤ)
    (obj : ∀ i j, F i j = (Module.finrank k ((g i).rep ⟶ j.rep.A) : ℤ))

include ss obj in
/-- Each occurrence of a unit column records exactly one action. -/
theorem action_columns :
    Nonempty (ModObj A.X (g r).rep ≃ {j // IsUnitColumn F r j}) := by
  let : PreservesFiniteColimits (actionLeft N A.X) := (actionLeft_exact A.X).2
  let := fun a => bundle_simple k g r A a
  let f : ModObj A.X (g r).rep → {j // IsUnitColumn F r j} := fun a =>
    ⟨SimpleClass.of (bundle k g r A a), by
      intro i
      let u : (SimpleClass.of (bundle k g r A a)).rep.A ≅ (g r).rep :=
        (leftActionMonad N A.X).forget.mapIso (SimpleClass.repOfIso (bundle k g r A a))
      rw [obj, (Linear.homCongr k (Iso.refl (g i).rep) u).finrank_eq]
      change (Module.finrank k ((g i).rep ⟶ (g r).rep) : ℤ) = _
      rw [simpleClass_hom_finrank]
      simp⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro a b eq
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp
      (show SimpleClass.of (bundle k g r A a) = SimpleClass.of (bundle k g r A b)
        from congrArg Subtype.val eq)
    exact action_eq_of_iso k g r A a b e
  intro j
  let : Finite (SimpleClass N) := FiniteAbelianCategory.finite_simples (k := k)
  have mult (i : SimpleClass N) : Module.finrank k (i.rep ⟶ j.val.rep.A) =
      Module.finrank k (i.rep ⟶ (g r).rep) := by
    obtain ⟨a, rfl⟩ := g.surjective i
    apply Nat.cast_injective (R := ℤ)
    rw [← obj, j.property, simpleClass_hom_finrank]
    simp
  let u := (ss j.val.rep.A).isoOfHomDimensions k (ss _) mult
  obtain ⟨a, ⟨e⟩⟩ := bundle_transport k g r A j.val.rep u
  exact ⟨a, Subtype.ext ((SimpleClass.of_eq_iff.mpr ⟨e.symm⟩).trans (SimpleClass.of_rep _))⟩

include ss obj in
/-- The count concerns actual algebra maps, even when the underlying
algebra is disconnected or the target carrier differs from the source. -/
theorem hom_columns {H : C} (h : ModuleInternalHom C (g r).rep (g r).rep H) :
    Nonempty ((A ⟶ endAlgebra h) ≃ {j // IsUnitColumn F r j}) := by
  obtain ⟨e⟩ := action_columns k ss g r A F obj
  exact ⟨(homActionEquiv A h).trans e⟩

include ss in
/-- The free-module factor has no zero columns, and its root multiplicity
counts algebra maps. The prescribed Gram matrix can be supplied by an
action table independently of the particular module category. -/
theorem hom_factor (G : Matrix I I ℤ)
    (gram : ∀ i j, moduleActionMatrix k A.X (g i) (g j) = G i j)
    {H : C} (h : ModuleInternalHom C (g r).rep (g r).rep H) :
    let _ : PreservesFiniteColimits (actionLeft N A.X) := (actionLeft_exact A.X).2
    let _ := LeftActionModules.finiteAbelian k A.X sep ss
    let _ := SimpleClass.fintype k (LeftActionModules N A.X)
    ∃ M : Matrix I (SimpleClass (LeftActionModules N A.X)) ℤ,
      (∀ i j, 0 ≤ M i j) ∧ M * Mᵀ = G ∧ (∀ j, ∃ i, M i j ≠ 0) ∧
      Nonempty ((A ⟶ endAlgebra h) ≃ {j // IsUnitColumn M r j}) := by
  let : PreservesFiniteColimits (actionLeft N A.X) := (actionLeft_exact A.X).2
  let := LeftActionModules.finiteAbelian k A.X sep ss
  let := SimpleClass.fintype k (LeftActionModules N A.X)
  obtain ⟨F, eq, obj⟩ := left_gram_factor k ss g A sep
  have pos (i j) : 0 ≤ F i j := by rw [obj]; exact Int.natCast_nonneg _
  let := SimpleClass.fintype k N
  have dom (j) : ∃ i, F i j ≠ 0 := by
    by_contra! z
    have zero (a : SimpleClass N) : Module.finrank k (a.rep ⟶ j.rep.A) = 0 := by
      obtain ⟨i, rfl⟩ := g.surjective a
      exact Nat.cast_eq_zero (R := ℤ) |>.mp ((obj i j).symm.trans (z i))
    have u : 𝟙 j.rep.A ≠ 0 := fun h => id_nonzero j.rep (Monad.Algebra.Hom.ext h)
    have p := Module.finrank_pos_iff_exists_ne_zero (R := k) (M := j.rep.A ⟶ j.rep.A)
    have d := (ss j.rep.A).finrank_map_sum k (𝟭 _) j.rep.A
    simp only [Functor.id_obj, zero, zero_mul, Finset.sum_const_zero] at d
    exact (p.mpr ⟨_, u⟩).ne' d
  exact ⟨F, pos, by ext i j; exact (eq i j).trans (gram i j), dom, hom_columns k ss g r A F obj h⟩

include ss sep in
/-- Each mutually orthogonal neighbor costs at least one unit of the
diagonal entry. The empty family gives the unconditional diagonal bound. -/
theorem hom_bound {S : Type*} [Fintype S] (G : Matrix I I ℤ)
    (gram : ∀ i j, moduleActionMatrix k A.X (g i) (g j) = G i j)
    {H : C} (h : ModuleInternalHom C (g r).rep (g r).rep H) (blocks : S → I)
    (hne : ∀ a, blocks a ≠ r) (meet : ∀ a, G r (blocks a) ≠ 0)
    (apart : ∀ a b, a ≠ b → G (blocks a) (blocks b) = 0) :
    Finite (A ⟶ endAlgebra h) ∧
    Nat.card (A ⟶ endAlgebra h) + Fintype.card S ≤ (G r r).toNat := by
  let : PreservesFiniteColimits (actionLeft N A.X) := (actionLeft_exact A.X).2
  let := LeftActionModules.finiteAbelian k A.X sep ss
  let := SimpleClass.fintype k (LeftActionModules N A.X)
  obtain ⟨M, pos, eq, _, ⟨e⟩⟩ := hom_factor k ss g r A sep G gram h
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e]
  exact unitColumn_bound M G r blocks pos eq hne meet apart

end CatLib.MixedGram
