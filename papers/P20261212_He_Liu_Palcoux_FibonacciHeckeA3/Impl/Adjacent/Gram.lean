module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Basic
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.MinimumAlgebra
public import CatLib.TensorCategory.Module.BimodulePresentation

/-! # Left-module Gram matrices on a second action

The columns are the multiplicities of the underlying objects of simple
left modules. A column supported at a single simple with multiplicity one
equips that simple with a left action.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Actions
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Matrix
open scoped Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C N : Type*} [Category* C] [FusionCategory ℂ C] [Category* N] [Abelian N]
    [Linear ℂ N] [MonoidalLeftAction C N] [LinearModuleCategory C N ℂ]
    [FiniteAbelianCategory ℂ N]
    (ss : ∀ n : N, IsFiniteSemisimple n)

/-- Free left modules give a nonnegative integral factorization of the
action matrix, recording their simple summands as columns. -/
theorem left_gram_factor {I : Type*} (g : I → SimpleClass N) (A : Mon C)
    (sep : IsSeparableAlgebraObject A.X) :
    let _ : PreservesFiniteColimits (actionLeft N A.X) := (actionLeft_exact A.X).2
    let _ := LeftActionModules.finiteAbelian ℂ A.X sep ss
    let _ := SimpleClass.fintype ℂ (LeftActionModules N A.X)
    ∃ F : Matrix I (SimpleClass (LeftActionModules N A.X)) ℤ,
      (∀ i j, (F * Fᵀ) i j = moduleActionMatrix ℂ A.X (g i) (g j)) ∧
      ∀ i j, F i j = (Module.finrank ℂ ((g i).rep ⟶ j.rep.A) : ℤ) := by
  let : PreservesFiniteColimits (actionLeft N A.X) := (actionLeft_exact A.X).2
  let := LeftActionModules.finiteAbelian ℂ A.X sep ss
  let := SimpleClass.fintype ℂ (LeftActionModules N A.X)
  let sem := LeftActionModules.semisimple N A.X ℂ sep ss
  let T := leftActionMonad N A.X
  let L (i : I) := T.free.obj (g i).rep
  let F : Matrix I (SimpleClass (LeftActionModules N A.X)) ℤ := Matrix.of fun i j =>
    (Module.finrank ℂ (j.rep ⟶ L i) : ℤ)
  refine ⟨F, ?_, ?_⟩
  · intro i j
    have adj : Module.finrank ℂ (L i ⟶ L j) =
        Module.finrank ℂ ((g i).rep ⟶ A.X ⊙ₗ (g j).rep) :=
      (LinearAdjunction.homEquiv ℂ T.adj (g i).rep (L j)).finrank_eq.symm
    unfold moduleActionMatrix
    rw [← adj, Matrix.mul_apply]
    have eq := (sem (L j)).finrank_map_sum ℂ (𝟭 _) (L i)
    simp only [Functor.id_obj] at eq
    rw [eq, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [F, Matrix.of_apply, transpose_apply, Nat.cast_mul,
      (sem (L i)).finrank_simple_swap ℂ a, mul_comm]
  · intro i j
    change (Module.finrank ℂ (j.rep ⟶ L i) : ℤ) = _
    rw [(sem (L i)).finrank_simple_swap ℂ j]
    exact congrArg Nat.cast (LinearAdjunction.homEquiv ℂ T.adj (g i).rep j.rep).finrank_eq.symm

/-- Test the incidence matrix of the left action over a small finite type. -/
def Model.ForcesRoot (r : Model) : Prop :=
  ∀ (J : Type) [Fintype J] (F : Matrix (Fin r.rank) J ℤ),
    (∀ i j, 0 ≤ F i j) → F * Fᵀ = r.leftGram → ∃ j, ∀ i, F i j = if i = r.root then 1 else 0

theorem Model.ForcesRoot.apply {r : Model} (h : r.ForcesRoot)
    {J : Type*} [Fintype J] (F : Matrix (Fin r.rank) J ℤ)
    (pos : ∀ i j, 0 ≤ F i j) (gram : F * Fᵀ = r.leftGram) :
    ∃ j, ∀ i, F i j = if i = r.root then 1 else 0 := by
  let e := (Fintype.equivFin J).symm
  let G := Matrix.of fun (i : Fin r.rank) j => F i (e j)
  have eq : G * Gᵀ = r.leftGram := by
    rw [← gram]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp]
    rfl
  obtain ⟨j, hj⟩ := h _ G (fun i j => pos i (e j)) eq
  exact ⟨e j, hj⟩

include ss in
/-- A unit column identifies the carrier of a simple left module with
the chosen root, giving a left module structure on the root. -/
theorem Model.action_on_root (r : Model) (g : Fin r.rank ≃ SimpleClass N)
    (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (gram : ∀ i j, moduleActionMatrix ℂ A.X (g i) (g j) = r.leftGram i j)
    (force : r.ForcesRoot) : Nonempty (ModObj A.X (g r.root).rep) := by
  let : PreservesFiniteColimits (actionLeft N A.X) := (actionLeft_exact A.X).2
  let := LeftActionModules.finiteAbelian ℂ A.X sep ss
  let := SimpleClass.fintype ℂ (LeftActionModules N A.X)
  obtain ⟨F, eq, obj⟩ := left_gram_factor ss g A sep
  have pos (i j) : 0 ≤ F i j := by rw [obj]; exact Int.natCast_nonneg _
  obtain ⟨j, hj⟩ := force.apply F pos (by ext i j; exact (eq i j).trans (gram i j))
  let : Finite (SimpleClass N) := FiniteAbelianCategory.finite_simples (k := ℂ)
  have mult (i : SimpleClass N) : Module.finrank ℂ (i.rep ⟶ j.rep.A) =
      Module.finrank ℂ (i.rep ⟶ (g r.root).rep) := by
    obtain ⟨a, rfl⟩ := g.surjective i
    apply Nat.cast_injective (R := ℤ)
    rw [← obj, hj, simpleClass_hom_finrank]
    simp
  let u := (ss j.rep.A).isoOfHomDimensions ℂ (ss _) mult
  let := LeftActionModules.action j.rep
  let : IsMonHom (Iso.refl A.X).hom := inferInstanceAs (IsMonHom (𝟙 A.X))
  exact ⟨ModObj.ofIso (Iso.refl A.X) u⟩

end CatLib.MoritaClassification.Actions
